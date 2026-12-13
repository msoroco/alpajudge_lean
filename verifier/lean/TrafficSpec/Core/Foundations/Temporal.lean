/-
  TrafficSpec.Core.Foundations.Temporal
  The temporal operators over a whole trace at once: every operator maps per-instant arrays to a
  per-instant array in one pass (or one pass plus O(1) window queries), so a formula costs
  O(|φ| · n log n) per grounding. Semantics and Derived both use these; nothing here knows what
  a formula or a road user is.

  Finite-trace policy: temporal evaluation ranges only over the recording. Events before its first
  observation or after its last are not counted. Lookback and lookahead windows are restricted to
  the recording, except that a minimum-duration requirement is false until the required duration
  (for a window measured along the path, the required distance) has elapsed within it; a search for
  a witness in a window behind (`onceWithin`) is decided by the recording's part of the window. A
  rising edge requires an observed false-to-true change and is false at the first observation.
  Accumulation may start at the recording boundary without
  asserting an onset there; a count of edges since a condition that has held at no observation so
  far is zero, and the time or heading change since such a condition became true is undefined.
  The recording boundary alone introduces no unknown; missing or uncertain inputs within the
  recording retain their uncertainty.
-/
import TrafficSpec.Core.Foundations.Time
import TrafficSpec.Core.Foundations.Unknown

namespace TrafficSpec
namespace Temporal

def const (n : Nat) (r : R) : Array R := Array.replicate n r

-- pointwise connectives
def zipAnd (a b : Array R) : Array R := Array.zipWith R.and a b
def zipOr (a b : Array R) : Array R := Array.zipWith R.or a b
def zipImplies (a b : Array R) : Array R := Array.zipWith R.implies a b
def mapNot (a : Array R) : Array R := a.map R.not
def allOf (n : Nat) (xs : List (Array R)) : Array R := xs.foldl zipAnd (const n R.t)
def anyOf (n : Nat) (xs : List (Array R)) : Array R := xs.foldl zipOr (const n R.f)

-- ---------------------------------------------------------------------------------------------
-- Unbounded operators: one backward or forward pass over the recording.
-- ---------------------------------------------------------------------------------------------
private def backward (tail : R) (step : R → R → R) (vals : Array R) : Array R :=
  let n := vals.size
  ((List.range n).reverse.foldl (fun (acc : Array R × R) i =>
    let r := step vals[i]! acc.2
    (acc.1.set! i r, r)) (Array.replicate n tail, tail)).1

private def forward (head : R) (step : R → R → R) (vals : Array R) : Array R :=
  let n := vals.size
  ((List.range n).foldl (fun (acc : Array R × R) i =>
    let r := step vals[i]! acc.2
    (acc.1.set! i r, r)) (Array.replicate n head, head)).1

/-- `always φ`: φ here and at every later observation of the recording. -/
def alwaysAll (φ : Array R) : Array R := backward R.t R.and φ
/-- `eventually φ`: φ here or at some later observation of the recording. -/
def eventuallyAll (φ : Array R) : Array R := backward R.f R.or φ
/-- Strong until: `ψ ∨ (φ ∧ until')`, false after the last observation. -/
def untilAll (φ ψ : Array R) : Array R :=
  let n := ψ.size
  ((List.range n).reverse.foldl (fun (acc : Array R × R) i =>
    let r := R.or ψ[i]! (R.and φ[i]! acc.2)
    (acc.1.set! i r, r)) (Array.replicate n R.f, R.f)).1
/-- Since: `ψ ∨ (φ ∧ since')`, false before the first observation. -/
def sinceAll (φ ψ : Array R) : Array R :=
  let n := ψ.size
  ((List.range n).foldl (fun (acc : Array R × R) i =>
    let r := R.or ψ[i]! (R.and φ[i]! acc.2)
    (acc.1.set! i r, r)) (Array.replicate n R.f, R.f)).1
/-- `once φ`: φ here or at some earlier observation of the recording. -/
def onceAll (φ : Array R) : Array R := forward R.f (fun v acc => R.or v acc) φ
/-- φ at the previous observation (`first` at the trace start). -/
def prevAll (first : R) (φ : Array R) : Array R :=
  (Array.range φ.size).map fun i => if i = 0 then first else φ[i - 1]!

-- ---------------------------------------------------------------------------------------------
-- Metric windows: positions per instant (time or path), a length d, per-instant values.
-- ---------------------------------------------------------------------------------------------
/-- φ at every observation in the window of length `d` behind each instant. False where less
    than `d` has elapsed since the first observation (the window reaches before the recording);
    unknown where a position inside the window is missing; where the window reaches back past
    positions missing at the start of the recording, false on a false observed inside it and
    unknown (`missing`) otherwise; unknown where it is covered but not adequately sampled. -/
def holdsForAll (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason) (φ : Array R) : Array R :=
  let wins := Time.backWindows pos d
  let agg := RangeAgg.build φ
  (Array.range φ.size).map fun i =>
    match wins[i]! with
    | none => R.u missing
    | some w =>
      if !w.covered then
        if w.j0 = 0 then R.f
        else if (agg.all w.j0 i).v = .f then R.f else R.u missing
      else if !w.adequate then R.u (.samplingGap op)
      else agg.all w.j0 i

/-- The value of φ at the latest observation `j` in `[j0, i]` at which ψ held: unknown where ψ is
    unknown at an observation later than any at which it held; none where ψ held nowhere in the range. -/
private def atLastAt (ψ φ : Array R) (j0 i : Nat) : Option R :=
  (List.range (i + 1 - j0)).foldl (fun (acc : Option R) k =>
    match acc with
    | some r => some r
    | none =>
      let j := i - k
      match ψ[j]!.v with
      | .t => some φ[j]!
      | .u => some ⟨.u, ψ[j]!.why⟩
      | .f => none) none

/-- φ at the last observation in the window of length `d` behind each instant at which ψ held,
    the window restricted to the recording. Unknown where a position is missing, where ψ is unknown
    later than any observation at which it held, and where the window is not adequately sampled (an
    unobserved later instant could be the last one at which ψ held); where ψ held at no observation
    of the window, false, or unknown (`missing`) where the window reaches back past positions
    missing at the start of the recording. -/
def atLastAll (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason) (ψ φ : Array R) : Array R :=
  let wins := Time.backWindows pos d
  (Array.range φ.size).map fun i =>
    match wins[i]! with
    | none => R.u missing
    | some w =>
      match atLastAt ψ φ w.j0 i with
      | some r => if !w.adequate then R.u (.samplingGap op) else r
      | none =>
        if !w.covered && w.j0 != 0 then R.u missing
        else if !w.adequate then R.u (.samplingGap op) else R.f

/-- The earliest observation `j ≥ i` known to lie in the window of length `d` ahead of `i` (its
    coordinate of the window's measure and `i`'s observed, at most `d` apart) at which φ is true;
    observations whose coordinate is missing are passed over. A position here and below is that
    coordinate (`Primitives.positions`: the time stamp, or the path length for a `.path` window). -/
def firstTrueAhead (pos : Array (Option Q)) (d : Q) (φ : Array R) (i : Nat) : Option Nat :=
  match pos[i]?.getD none with
  | none => none
  | some pi =>
    let rec go (j : Nat) (fuel : Nat) : Option Nat :=
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match pos[j]?.getD none with
        | some pj =>
          if Q.gt (Q.sub pj pi) d then none
          else if φ[j]!.v = .t then some j
          else go (j + 1) fuel
        | none => go (j + 1) fuel
    go i (φ.size - i)

/-- φ at some observation in the window of length `d` ahead, the window restricted to the
    recording. True where φ is true at an observation known to lie in the window, whatever is
    unknown or sparsely sampled elsewhere; otherwise unknown where a coordinate of the window's
    measure is missing in the window or the window is not adequately sampled; false where φ is false
    at every observation of the window's recorded part; unknown otherwise, also where the window
    reaches past coordinates missing at the end of the recording (`missing`). -/
def withinAll (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason) (φ : Array R) : Array R :=
  let wins := Time.forwardWindows pos d
  let agg := RangeAgg.build φ
  (Array.range φ.size).map fun i =>
    match wins[i]! with
    | none => if (firstTrueAhead pos d φ i).isSome then R.t else R.u missing
    | some w =>
      let a := agg.any i w.jl
      if a.v = .t then R.t
      else if !w.adequate then R.u (.samplingGap op)
      else if w.covered || w.jl + 1 = φ.size then a else R.or a (R.u missing)

/-- The latest observation `j ≤ i` known to lie in the window of length `d` behind `i` (its position
    and `i`'s observed, at most `d` apart) at which φ is true; observations whose position is
    missing are passed over. -/
def latestTrueBehind (pos : Array (Option Q)) (d : Q) (φ : Array R) (i : Nat) : Option Nat :=
  match pos[i]?.getD none with
  | none => none
  | some pi =>
    let rec go (j : Nat) (fuel : Nat) : Option Nat :=
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match pos[j]?.getD none with
        | some pj =>
          if Q.gt (Q.sub pi pj) d then none
          else if φ[j]!.v = .t then some j
          else if j = 0 then none else go (j - 1) fuel
        | none => if j = 0 then none else go (j - 1) fuel
    go i (i + 1)

/-- φ at some observation in the window of length `d` behind each instant, the window clipped to the
    recording. True where φ is true at an observation known to lie in the window, whatever is
    unknown or sparsely sampled elsewhere; otherwise unknown where a position in the window is
    missing or the window is not adequately sampled; false where φ is false at every observation
    of the window's recorded part; unknown otherwise, also where the window reaches back past
    positions missing at the start of the recording (`missing`). The recording's start alone never
    makes it unknown: false says φ was not observed in the recording's part of the window, not that
    it did not hold before. -/
def onceWithinAll (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason) (φ : Array R) : Array R :=
  let wins := Time.backWindows pos d
  let agg := RangeAgg.build φ
  (Array.range φ.size).map fun i =>
    match wins[i]! with
    | none => if (latestTrueBehind pos d φ i).isSome then R.t else R.u missing
    | some w =>
      let a := agg.any w.j0 i
      if a.v = .t then R.t
      else if !w.adequate then R.u (.samplingGap op)
      else if w.covered || w.j0 = 0 then a else R.or a (R.u missing)

/-- Smallest `k ≥ i` whose value satisfies `p` (size when none), per instant. -/
def nextWhere (vals : Array R) (p : Tri → Bool) : Array Nat :=
  let n := vals.size
  (List.range n).reverse.foldl (fun (acc : Array Nat) i =>
    acc.set! i (if p vals[i]!.v then i else acc[i + 1]!)) (Array.replicate (n + 1) n)

/-- The observation `b ≥ i` that witnesses `untilWithin` at `i`: ψ true at `b`, φ true at every
    observation from `i` up to, not including, `b`, and the stretch from `i` to `b` adequately
    sampled (every coordinate of the window's measure in it observed, consecutive ones at most `d/2`
    apart) with `b` at most `d` ahead. What lies after `b` is not read. -/
def untilWitness (pos : Array (Option Q)) (d : Q) (φ ψ : Array R) (i : Nat) : Option Nat :=
  match pos[i]?.getD none with
  | none => none
  | some pi =>
    let rec go (j : Nat) (prev : Q) (fuel : Nat) : Option Nat :=
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match pos[j]?.getD none with
        | none => none
        | some pj =>
          if Q.gt (Q.sub pj pi) d || Q.gt (Q.sub pj prev) (Q.half d) then none
          else if ψ[j]!.v = .t then some j
          else if φ[j]!.v = .t then go (j + 1) pj fuel
          else none
    go i pi (φ.size - i)

/-- Strong until restricted to the window ahead and to the recording: ∃ j in the window, ψ at j
    and φ at every observation from here to just before j. True where such a `j` is confirmed and
    the stretch from here to it is adequately sampled (`untilWitness`), whatever is unknown, missing
    or sparsely sampled after it; otherwise unknown where a coordinate of the window's measure is
    missing in the window or the window is not adequately sampled; false where ψ is false at every
    observation up to the first failure of φ or the window's end. Where the window reaches past
    coordinates missing at the end of the recording, the unobserved remainder counts as unknown
    (`missing`) unless φ already failed. -/
def untilWithinAll (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason) (φ ψ : Array R) : Array R :=
  let wins := Time.forwardWindows pos d
  let aggφ := RangeAgg.build φ
  let aggψ := RangeAgg.build ψ
  let firstψ := nextWhere ψ (· = .t)
  let firstφf := nextWhere φ (· = .f)
  (Array.range φ.size).map fun i =>
    match wins[i]! with
    | none => if (untilWitness pos d φ ψ i).isSome then R.t else R.u missing
    | some w =>
      if !w.adequate then
        if (untilWitness pos d φ ψ i).isSome then R.t else R.u (.samplingGap op)
      else
        let b := firstψ[i]!
        -- φ at every observation from i up to, not including, b (empty when b = i)
        let φBefore (b : Nat) : R := if b ≤ i then R.t else aggφ.all i (b - 1)
        let witnessed : R :=
          if b ≤ w.jl && (φBefore b).v = .t then R.t
          else
            -- false only if every candidate fails: ψ false up to the first φ failure (or the window end)
            let a := firstφf[i]!
            let hi := min a w.jl
            let ψany := aggψ.any i hi
            if ψany.v = .f then R.f
            else
              let why := (if ψany.v = .u then ψany.why else []) ++
                (if b ≤ w.jl then (φBefore b).why else [])
              ⟨.u, why⟩
        if w.covered || w.jl + 1 = φ.size then witnessed
        else R.or witnessed (R.and (R.u missing) (aggφ.all i w.jl))

-- ---------------------------------------------------------------------------------------------
-- Runs and counts
-- ---------------------------------------------------------------------------------------------
/-- The first instant of the latest run of true values ending at the latest true instant ≤ i:
    "since φ became true". `none` before any true; an error where an unknown value hides the
    run's start; the first observation where the run reaches it (counted from the recording's
    start, no onset asserted there). -/
def runStartAll (op : String) (vals : Array R) : Array (Except UnknownReason (Option Nat)) :=
  let n := vals.size
  ((List.range n).foldl (fun (acc : Array (Except UnknownReason (Option Nat)) × Except UnknownReason (Option Nat)) i =>
    let v := vals[i]!
    let st : Except UnknownReason (Option Nat) :=
      match v.v with
      | .t =>
        if i = 0 then .ok (some 0)
        else match vals[i - 1]!.v with
          | .t => acc.2
          | .f => .ok (some i)
          | .u => .error (vals[i - 1]!.why.head?.getD (.malformed op))
      | .f => acc.2
      | .u => .error (v.why.head?.getD (.malformed op))
    (acc.1.push st, st)) (Array.mkEmpty n, .ok none)).1

/-- Path length over which `holds` has held continuously up to each instant, from the first
    observation where the run reaches it: zero where it does not hold, unknown where it is unknown,
    where an unknown value hides the run's start, or where the path length is missing. -/
def distanceWhileAll (pathPos : Array (Option Q)) (holds : Array R) : Array QR :=
  let starts := runStartAll "distance_while" holds
  (Array.range holds.size).map fun i =>
    match holds[i]!.v with
    | .f => .ok Q.zero
    | .u => .error (holds[i]!.why.head?.getD (.malformed "distance_while"))
    | .t =>
      match starts[i]! with
      | .error e => .error e
      | .ok none => .ok Q.zero
      | .ok (some j) =>
        match pathPos[i]!, pathPos[j]! with
        | some pi, some pj => .ok (Q.sub pi pj)
        | _, _ => .error (.absentAtom "kin_path_length")

/-- Rising edges of `edge` since the start of the latest run of `sinceφ` (the first observation
    where that run reaches it), per instant; no edge at the first observation. Zero where `sinceφ`
    is false at every observation so far; unknown where an unknown value hides the run's start. -/
def countEdgesAll (op : String) (edge sinceφ : Array R) : Array (Except UnknownReason Nat) :=
  let n := edge.size
  let starts := runStartAll op sinceφ
  -- edge k: true when edge[k] = t and edge[k-1] = f; unknown when either is unknown
  let edgeVal : Array (Except UnknownReason Bool) := (Array.range n).map fun k =>
    if k = 0 then .ok false
    else match edge[k]!.v, edge[k - 1]!.v with
      | .u, _ => .error (edge[k]!.why.head?.getD (.malformed "count"))
      | _, .u => .error (edge[k - 1]!.why.head?.getD (.malformed "count"))
      | .t, .f => .ok true
      | _, _ => .ok false
  let prefT := (List.range n).foldl (fun (acc : Array Nat) k =>
    acc.push (acc[k]! + (match edgeVal[k]! with | .ok true => 1 | _ => 0))) #[0]
  let prefU := (List.range n).foldl (fun (acc : Array Nat) k =>
    acc.push (acc[k]! + (match edgeVal[k]! with | .error _ => 1 | _ => 0))) #[0]
  let nextU := (List.range n).reverse.foldl (fun (acc : Array Nat) k =>
    acc.set! k (match edgeVal[k]! with | .error _ => k | _ => acc[k + 1]!)) (Array.replicate (n + 1) n)
  (Array.range n).map fun i =>
    match starts[i]! with
    | .error e => .error e
    | .ok none => .ok 0
    | .ok (some j) =>
      -- edges at k ∈ (j, i]
      if prefU[i + 1]! - prefU[j + 1]! > 0 then
        match edgeVal[nextU[j + 1]!]! with | .error e => .error e | _ => .error (.malformed op)
      else .ok (prefT[i + 1]! - prefT[j + 1]!)

/-- φ here and not at the previous observation, as a three-valued conjunction: false at the first
    observation, where φ is false here, or true at the previous observation; true where φ is true
    here and false before; unknown otherwise, with the reasons of the values it could not settle. -/
def risesAll (φ : Array R) : Array R :=
  (Array.range φ.size).map fun i =>
    if i = 0 then R.f else R.and φ[i]! (R.not φ[i - 1]!)

/-- Seconds since φ last became true: from the start of the latest run of true values, the first
    observation where that run reaches it (counted from there, no onset asserted); unknown where an
    unknown value hides that start; undefined where φ has held at no observation so far (there is
    no such event in the recording). -/
def sinceRiseAll (times : Array Q) (φ : Array R) : Array QR :=
  let starts := runStartAll "since_rise" φ
  (Array.range φ.size).map fun i =>
    match starts[i]! with
    | .error e => .error e
    | .ok none => .error (.undefined "since_rise")
    | .ok (some j) => .ok (Q.sub times[i]! times[j]!)

/-- First instant ≤ i at which `vals` is true; an error if an unknown precedes it. A first true at
    index 0 is an upper bound on the true onset, which the caller must treat as such. -/
def firstTrueAll (vals : Array R) : Array (Except UnknownReason (Option Nat)) :=
  let n := vals.size
  ((List.range n).foldl (fun (acc : Array (Except UnknownReason (Option Nat)) × Except UnknownReason (Option Nat)) i =>
    let st : Except UnknownReason (Option Nat) :=
      match acc.2 with
      | .ok (some j) => .ok (some j)
      | .error e => .error e
      | .ok none =>
        match vals[i]!.v with
        | .t => .ok (some i)
        | .f => .ok none
        | .u => .error (vals[i]!.why.head?.getD (.malformed "first"))
    (acc.1.push st, st)) (Array.mkEmpty n, .ok none)).1


-- ---------------------------------------------------------------------------------------------
-- Lengths: every operator returns one value per observation of the array it walks.
-- ---------------------------------------------------------------------------------------------
section Lengths

/-- A left fold whose step keeps the length of the array it carries keeps the initial length. -/
theorem size_foldl_carry {α β : Type} (l : List Nat) (f : Array α × β → Nat → Array α × β)
    (hf : ∀ acc i, (f acc i).1.size = acc.1.size) (init : Array α × β) :
    (l.foldl f init).1.size = init.1.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl]; rw [ih, hf]

theorem size_const (n : Nat) (r : R) : (const n r).size = n := by simp [const]
theorem size_zipAnd (a b : Array R) : (zipAnd a b).size = min a.size b.size := by simp [zipAnd]
theorem size_zipOr (a b : Array R) : (zipOr a b).size = min a.size b.size := by simp [zipOr]
theorem size_zipImplies (a b : Array R) : (zipImplies a b).size = min a.size b.size := by simp [zipImplies]
theorem size_mapNot (a : Array R) : (mapNot a).size = a.size := by simp [mapNot]

private theorem size_backward (tail : R) (step : R → R → R) (vals : Array R) :
    (backward tail step vals).size = vals.size := by
  unfold backward; rw [size_foldl_carry] <;> simp

private theorem size_forward (head : R) (step : R → R → R) (vals : Array R) :
    (forward head step vals).size = vals.size := by
  unfold forward; rw [size_foldl_carry] <;> simp

theorem size_alwaysAll (φ : Array R) : (alwaysAll φ).size = φ.size := size_backward _ _ _
theorem size_eventuallyAll (φ : Array R) : (eventuallyAll φ).size = φ.size := size_backward _ _ _
theorem size_onceAll (φ : Array R) : (onceAll φ).size = φ.size := size_forward _ _ _
theorem size_untilAll (φ ψ : Array R) : (untilAll φ ψ).size = ψ.size := by
  unfold untilAll; rw [size_foldl_carry] <;> simp
theorem size_sinceAll (φ ψ : Array R) : (sinceAll φ ψ).size = ψ.size := by
  unfold sinceAll; rw [size_foldl_carry] <;> simp
theorem size_prevAll (first : R) (φ : Array R) : (prevAll first φ).size = φ.size := by simp [prevAll]
theorem size_holdsForAll (pos : Array (Option Q)) (d : Q) (op : String) (w : UnknownReason) (φ : Array R) :
    (holdsForAll pos d op w φ).size = φ.size := by simp [holdsForAll]
theorem size_atLastAll (pos : Array (Option Q)) (d : Q) (op : String) (w : UnknownReason) (ψ φ : Array R) :
    (atLastAll pos d op w ψ φ).size = φ.size := by simp [atLastAll]
theorem size_withinAll (pos : Array (Option Q)) (d : Q) (op : String) (w : UnknownReason) (φ : Array R) :
    (withinAll pos d op w φ).size = φ.size := by simp [withinAll]
theorem size_onceWithinAll (pos : Array (Option Q)) (d : Q) (op : String) (w : UnknownReason) (φ : Array R) :
    (onceWithinAll pos d op w φ).size = φ.size := by simp [onceWithinAll]
theorem size_untilWithinAll (pos : Array (Option Q)) (d : Q) (op : String) (w : UnknownReason) (φ ψ : Array R) :
    (untilWithinAll pos d op w φ ψ).size = φ.size := by simp [untilWithinAll]
theorem size_distanceWhileAll (pathPos : Array (Option Q)) (holds : Array R) :
    (distanceWhileAll pathPos holds).size = holds.size := by simp [distanceWhileAll]
theorem size_countEdgesAll (op : String) (edge sinceφ : Array R) :
    (countEdgesAll op edge sinceφ).size = edge.size := by simp [countEdgesAll]
theorem size_risesAll (φ : Array R) : (risesAll φ).size = φ.size := by simp [risesAll]
theorem size_sinceRiseAll (times : Array Q) (φ : Array R) : (sinceRiseAll times φ).size = φ.size := by
  simp [sinceRiseAll]

end Lengths

-- ---------------------------------------------------------------------------------------------
-- A window that reaches before the recording's first observation is false.
-- ---------------------------------------------------------------------------------------------
section HoldsFor

theorem holdsForAll_getElem! (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason)
    (φ : Array R) (i : Nat) (hi : i < φ.size) :
    (holdsForAll pos d op missing φ)[i]! =
      match (Time.backWindows pos d)[i]! with
      | none => R.u missing
      | some w =>
        if !w.covered then
          if w.j0 = 0 then R.f
          else if ((RangeAgg.build φ).all w.j0 i).v = .f then R.f else R.u missing
        else if !w.adequate then R.u (.samplingGap op)
        else (RangeAgg.build φ).all w.j0 i := by
  unfold holdsForAll
  rw [getElem!_pos _ i (by simpa using hi)]
  simp

/-- At an instant whose window is not covered and starts at the first observation (less than the
    window has elapsed within the recording), the result is false. -/
theorem holdsForAll_short (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason)
    (φ : Array R) (i : Nat) (w : Time.Back) (hi : i < φ.size) (hw : (Time.backWindows pos d)[i]! = some w)
    (hc : w.covered = false) (h0 : w.j0 = 0) :
    (holdsForAll pos d op missing φ)[i]! = R.f := by
  rw [holdsForAll_getElem! pos d op missing φ i hi, hw]
  simp [hc, h0]

/-- At an instant whose window is not covered, a false observation `j` with `w.j0 ≤ j ≤ i` makes
    the result false. -/
theorem holdsForAll_uncovered_of_f (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason)
    (φ : Array R) (i : Nat) (w : Time.Back) (hi : i < φ.size) (hw : (Time.backWindows pos d)[i]! = some w)
    (hc : w.covered = false) (j : Nat) (hj0 : w.j0 ≤ j) (hji : j ≤ i) (hf : φ[j]!.v = .f) :
    (holdsForAll pos d op missing φ)[i]! = R.f := by
  rw [holdsForAll_getElem! pos d op missing φ i hi, hw]
  by_cases h0 : w.j0 = 0
  · simp [hc, h0]
  · simp [hc, h0, RangeAgg.all_f_of_witness φ w.j0 i j hi hj0 hji hf, R.f]

/-- At an instant whose window is not covered, starts after the first observation (the positions
    before it are missing) and holds no false observation in `[w.j0, i]`, the result is unknown for
    the missing positions. -/
theorem holdsForAll_uncovered_of_no_f (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason)
    (φ : Array R) (i : Nat) (w : Time.Back) (hi : i < φ.size) (hw : (Time.backWindows pos d)[i]! = some w)
    (hc : w.covered = false) (h0 : w.j0 ≠ 0) (hn : ∀ j, w.j0 ≤ j → j ≤ i → φ[j]!.v ≠ .f) :
    (holdsForAll pos d op missing φ)[i]! = R.u missing := by
  rw [holdsForAll_getElem! pos d op missing φ i hi, hw]
  have : ((RangeAgg.build φ).all w.j0 i).v ≠ .f := fun hf =>
    let ⟨j, h1, h2, _, h3⟩ := RangeAgg.all_f_witness φ w.j0 i hf
    hn j h1 h2 h3
  simp [hc, h0, this]

/-- A false at an instant whose window is not covered: the window starts at the first observation,
    or it holds a false observation. -/
theorem holdsForAll_uncovered_f (pos : Array (Option Q)) (d : Q) (op : String) (missing : UnknownReason)
    (φ : Array R) (i : Nat) (w : Time.Back) (hi : i < φ.size) (hw : (Time.backWindows pos d)[i]! = some w)
    (hc : w.covered = false) (hf : (holdsForAll pos d op missing φ)[i]!.v = .f) :
    w.j0 = 0 ∨ ∃ j, w.j0 ≤ j ∧ j ≤ i ∧ j < φ.size ∧ φ[j]!.v = .f := by
  rw [holdsForAll_getElem! pos d op missing φ i hi, hw] at hf
  simp only [hc, Bool.not_false, if_true] at hf
  by_cases h0 : w.j0 = 0
  · exact Or.inl h0
  · right
    simp only [h0, if_false] at hf
    split at hf
    · obtain ⟨j, h1, h2, _, h3⟩ := RangeAgg.all_f_witness φ w.j0 i ‹_›
      exact ⟨j, h1, h2, by omega, h3⟩
    · simp [R.u] at hf

end HoldsFor

end Temporal
end TrafficSpec
