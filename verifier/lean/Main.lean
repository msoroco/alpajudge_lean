/-
  monitor — decode traces at run time, evaluate the registered rules, print the report.

    monitor --manifest <m.json> [--reading <r.json>] [--rules id,id,...] [--incomplete set,set,...] [--subject-only] [--json [--segments]] <trace.json>...

  `--incomplete` names the rule-set ids (`#requiredBy:<conduct>`, `#lawful:…`) the run declares
  incomplete: there a `requiredBy` is never false and a `lawful` never true, unknown instead.

  `--subject-only` reports the reported rules alone, each with only the groundings that bind its
  subject binder (its first) to the trace's subject (the scenes' `subject` tracks after identity
  merging); a rule with no binder keeps its one grounding. Each grounding kept is evaluated as
  without the flag, over the same setup, so its lines are the same; the groundings left out, and
  the rules the reported ones compose, are not evaluated for the report (a composed rule is still
  read wherever a reported rule reads it). A trace whose scenes name no subject is refused.

  One report per trace. With `--segments` (JSON only), after the report's lines and before the
  subject line, one line per grounding line, in the same order:
    {"kind":"segments","rule":R,"grounding":{binder:track,...},
     "segments":[{"from":ms,"to":ms,"verdict":tag,"reasons":[reason tag,...]},...]}
  The segments are the grounding's timeline as evaluated on the whole trace, with its reasons: each
  is a maximal run of consecutive observations whose verdicts are equal, unknown reasons included,
  `from`/`to` the times of its first and last observation; `reasons` are the verdict's reason tags,
  duplicates removed, empty for a decided verdict. Together they cover every observation once, in
  order, so a reader can join the verdicts and reasons of any stretch of the trace without
  evaluating again. Every other line is the same with and without the flag. Exit status 2 on a decode error or a trace the admission refuses, 0
  otherwise: verdicts are the report's business, not the process's.
-/
import TrafficSpec
import TrafficSpec.Core.Runtime.Decode

open TrafficSpec

structure Opts where
  manifest : Option String := none
  reading : Option String := none
  rules : Option (List String) := none
  json : Bool := false
  segments : Bool := false
  traces : List String := []
  incomplete : List String := []
  subjectOnly : Bool := false

partial def parseArgs : List String → Opts → Except String Opts
  | [], o => pure o
  | "--manifest" :: p :: rest, o => parseArgs rest { o with manifest := some p }
  | "--reading" :: p :: rest, o => parseArgs rest { o with reading := some p }
  | "--rules" :: ids :: rest, o => parseArgs rest { o with rules := some ((ids.splitOn ",").map (·.trimAscii.toString)) }
  | "--incomplete" :: ids :: rest, o => parseArgs rest { o with incomplete := (ids.splitOn ",").map (·.trimAscii.toString) |>.filter (· != "") }
  | "--json" :: rest, o => parseArgs rest { o with json := true }
  | "--segments" :: rest, o => parseArgs rest { o with segments := true }
  | "--subject-only" :: rest, o => parseArgs rest { o with subjectOnly := true }
  | p :: rest, o => if p.startsWith "--" then throw s!"unknown option {p}" else parseArgs rest { o with traces := o.traces ++ [p] }

def readJson {α : Type} (dec : Lean.Json → Decode.D α) (path : String) : IO α := do
  let text ← IO.FS.readFile path
  match Decode.parse dec text with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- The JSON line naming the trace's subject as the groundings name it (the scenes' `subject`
    tracks after identity merging, distinct, in order) and each reported rule's subject binder
    (its first binder), so a reader can tell the groundings that judge the subject from the others. -/
def subjectLine (rules targets : List Rule) (τ : Trace) (ρ : Reading) (m : Manifest) : String :=
  let ego : List TrackId := match Grounding.Setup.admit (rules.map (Concept.expandRule allConcepts)) (maskTrace m τ) ρ m.reidGap with
    | .ok S => (τ.filterMap fun s => (Grounding.canonicalScene S.cm s).subject).eraseDups
    | .error _ => []
  let binders := targets.map fun (r : Rule) => (r.id, match r.subject with | some b => Lean.Json.str b | none => Lean.Json.null)
  (Lean.Json.mkObj [("kind", "subject"), ("ego", Lean.Json.arr (ego.map fun (t : TrackId) => (Lean.toJson t)).toArray),
    ("binders", Lean.Json.mkObj binders)]).compress

/-- The report of `--subject-only` (see the header): `Monitor.check` for the reported rules alone,
    each grounding kept evaluated by `Grounding.evaluate` over the setup `Monitor.check` builds. -/
def checkSubject (rules targets : List Rule) (τ : Trace) (ρ : Reading) (m : Manifest) (cs : List Concept)
    (incomplete : List String) : Except (List String) Monitor.Report := do
  let rules := rules.map (Concept.expandRule cs)
  let S ← (Grounding.Setup.admit rules (maskTrace m τ) ρ m.reidGap).map (·.withSets none incomplete)
  let ego := (τ.filterMap fun s => (Grounding.canonicalScene S.cm s).subject).eraseDups
  if ego.isEmpty then throw ["no scene names a subject, so --subject-only keeps no grounding"]
  let ids := targets.map (·.id)
  let per := (rules.filter fun (r : Rule) => ids.contains r.id).map fun (r : Rule) =>
    let sup := support rules r m
    let abs := RuleSet.abstractionsOf rules r
    let sd := RuleSet.sampledDurationOf rules r
    match sup with
    | .unsupported _ => ({ rule := r.id, surrogate := r.surrogate, permission := r.permission, abstractions := abs, sampledDuration := sd, support := sup, groundings := 0, live := false,
                           violated := 0, compliant := 0, notApplicable := 0, unknown := 0 : Monitor.RuleLine }, ([] : List Monitor.Row))
    | _ =>
      let kept := (Grounding.groundings S r).filter fun (g : Grounding.Grounding) =>
        match r.subject, g.assign.head? with
        | some b, some (n, t) => n == b && ego.contains t
        | _, _ => true
      let evaluated := kept.map fun (g : Grounding.Grounding) =>
        let tl := Grounding.evaluate S r g
        (g, tl, Grounding.episode (tl.verdicts.toList.map Prod.snd))
      let rows : List Monitor.Row := evaluated.map fun (e : Grounding.Grounding × Grounding.Timeline × Verdict) =>
        let vs : List Verdict := e.2.1.verdicts.toList.map Prod.snd
        { rule := r.id, surrogate := r.surrogate, support := sup, grounding := e.1, episode := e.2.2,
          timeline := e.2.1.verdicts, unknowns := Monitor.histogram vs, residues := r.residues, abstractions := abs, sampledDuration := sd }
      let eps : List Verdict := rows.map Monitor.Row.episode
      ({ rule := r.id, surrogate := r.surrogate, permission := r.permission, abstractions := abs, sampledDuration := sd, support := sup, groundings := rows.length,
         live := evaluated.any (fun e => e.2.1.live),
         violated := if r.permission then 0 else Monitor.countVerdict eps (· == Verdict.violated),
         compliant := if r.permission then 0 else Monitor.countVerdict eps (· == Verdict.compliant),
         notApplicable := Monitor.countVerdict eps (· == Verdict.notApplicable), unknown := Monitor.countVerdict eps Monitor.isUnknown : Monitor.RuleLine }, rows)
  pure { source := m.source, instants := τ.length, gap := m.reidGap, rules := per.map (·.1), rows := per.flatMap (·.2) }

/-- The `segments` line of one grounding of the report (see the header). -/
def segmentsLine (row : Monitor.Row) : String :=
  (Lean.Json.mkObj [("kind", "segments"), ("rule", row.rule),
    ("grounding", Lean.Json.mkObj (row.grounding.assign.map fun (n, t) => (n, Lean.Json.num t))),
    ("segments", Lean.Json.arr ((Monitor.runs row.timeline).map fun (a, b, v) =>
      Lean.Json.mkObj [("from", Lean.Json.num a), ("to", Lean.Json.num b), ("verdict", v.tag),
        ("reasons", Lean.Json.arr ((v.reasons.map UnknownReason.tag).eraseDups.map Lean.Json.str).toArray)]).toArray)]).compress

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => do IO.eprintln e; return (2 : UInt32)
  let some mpath := opts.manifest | do IO.eprintln "monitor: --manifest is required"; return (2 : UInt32)
  if opts.traces.isEmpty then IO.eprintln "monitor: no trace given"; return (2 : UInt32)
  if opts.segments && !opts.json then IO.eprintln "monitor: --segments goes with --json"; return (2 : UInt32)
  try
    let m ← readJson Decode.manifest mpath
    if !m.complete then
      IO.eprintln s!"monitor: manifest {m.source} is not complete over the atom ids ({m.absentIds.length} unlisted or unknown)"
    let ρ ← match opts.reading with
      | some p => readJson Decode.reading p
      | none => pure ({} : Reading)
    -- the rules reported, and the rules registered for their evaluation: each reported rule with
    -- every rule it composes, and the whole library where one reads a rule-set operator
    let targets : List Rule := match opts.rules with
      | some ids => allRules.filter fun (r : Rule) => ids.contains r.id
      | none => allRules
    let rules := RuleSet.registered allRules targets
    let reported := targets.map (fun (r : Rule) => r.id)
    for path in opts.traces do
      let τ ← readJson Decode.trace path
      let checked := if opts.subjectOnly then checkSubject rules targets τ ρ m allConcepts opts.incomplete
        else Monitor.check rules τ ρ m allConcepts opts.incomplete
      match checked with
      | .ok rep =>
        let rep := { rep with rules := rep.rules.filter (fun (l : Monitor.RuleLine) => reported.contains l.rule), rows := rep.rows.filter (fun (w : Monitor.Row) => reported.contains w.rule) }
        IO.print (if opts.json then Monitor.renderJsonLines rep else Monitor.renderText rep)
        if opts.segments then
          for w in rep.rows do IO.println (segmentsLine w)
        if opts.json then IO.println (subjectLine rules targets τ ρ m)
      | .error ds =>
        IO.eprintln s!"monitor: {path}: the trace is not admitted: {"; ".intercalate ds}"
        return (2 : UInt32)
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"monitor: {e}"
    return (2 : UInt32)
