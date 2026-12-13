/-
  NRS_484B_257_2_o1 — NRS-484B-257-2

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    g1 (exception): Except when traffic is being controlled by a police officer
    g2 (exception): or a traffic-control signal:
    g3 (boilerplate): 2.
    g4 (subject): The driver of a vehicle
    g5 (obligation): shall stop in obedience to a stop sign or yield in compliance with a yield sign,
    g6 (reference): in compliance with the manner prescribed in subsection 1 [NRS-484B-257-1],
    g7 (condition): prior to entering an intersection
    g8 (condition): if a stop sign or a yield sign is erected at one or more entrances thereto
    g9 (condition): although not a part of a through highway
    g10 (sibling): and shall proceed cautiously, yielding to vehicles not so obligated to stop or yield and which are within the intersection or approaching so closely as to constitute an immediate hazard during the time such driver is moving across or within the intersection.

  Elements (span → atoms, derived):
    g1: atoms ['dev.human_direction', 'dev.governs', 'ru.aggregate=DEF-NRS-484A-285::traffic', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived []
    g2: atoms ['dev.traffic_signal', 'dev.governs', 'dev.inoperative'], derived []
    g4: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    g5: atoms ['dev.stop_sign', 'dev.yield_sign', 'dev.governs'], derived []
    g7: atoms ['rel.occupies', 'st.intersection', 'st.lane_enters', 'st.travel_region'], derived []
    g8: atoms ['dev.stop_sign', 'dev.yield_sign', 'dev.governs', 'st.lane_enters', 'st.travel_region', 'rel.occupies'], derived []

  Compositions (span → node, as, map):
    g6: NRS_484B_257_1_o1 as compliance map {'x': 'x'}

  No effect (span → node, reason; no formula reads it, its witnesses evaluate it beside this rule):
    g6: NRS_484B_257_1_o2 cumulative map {'x': 'x'} — witnesses no_effect_1_complied, no_effect_1_broken

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_257_2_o1

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

def zeroMetres : Term := .lit Q.zero .metre

/-
  How each span is written:
    g4: the class `ru_aggregate x "DEF-NRS-484A-320::vehicle"`.
    g7: the entry of x into intersection i is `rises (rel_occupies x i)`, i an `intersection`.
        The approach carrier c is a `travel_region` with `st_lane_enters c i` that x occupies at the
        entry or at the observation before it. "At the observation before" is written
        `rises (not (rel_occupies x c))` (x on c before, not now); with `rel_occupies x c` it is
        "at t or at the observation before", as the record's applicability states. The carrier is
        not the intersection it enters (`not (same c i)`): an intersection is itself a travel
        region but no approach carrier, and the source records no entry for it.
    g8: a `stop_sign` or `yield_sign` device d with `dev_governs d c` (the sign governing the
        carrier x occupies).
    g1: lifts the duty (negated in the applicability): x is traffic
        (`ru_aggregate x "DEF-NRS-484A-285::traffic"`, the controlled traffic being x's own) and a
        `human_direction` device of role `police_officer` governs c or i.
    g2: lifts the duty (negated in the applicability): a `traffic_signal` device governing c or i
        in operation: `dev_inoperative` false and not showing `dark` (the record's "state not dark",
        read through the signal head's state, `dev_traffic_signal_shows`).
    g5/g6: the obligation is the composition `.rule "NRS_484B_257_1_o1" [("x","x")]`
        (as = compliance): the stop or yield in the manner subsection 1 prescribes.
    g9: residue (concessive, no condition).
  No choice beyond the record's mapping was made; no narrowing is declared.
-/

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

def vC : Arg := .var "c"
def vI : Arg := .var "i"

/-- A device `d` governs the carrier `c` or the intersection `i`. -/
def governsCOrI (d : String) : Formula :=
  .or (.atom "dev_governs" [.var d, vC] []) (.atom "dev_governs" [.var d, vI] [])

/-- g1: traffic (x's own) controlled by a police officer governing c or i. -/
def policeControls : Formula :=
  .and (.atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-285::traffic"] [])
    (.existsDevice (.lit "human_direction") "h"
      (.and (.atom "dev_human_direction_role" [.var "h", .lit "police_officer"] [])
        (governsCOrI "h")))

/-- g2: a traffic-control signal governing c or i in operation (not inoperative, not dark). -/
def signalControls : Formula :=
  .existsDevice (.lit "traffic_signal") "s"
    (.and (governsCOrI "s")
      (.and (.not (.atom "dev_inoperative" [.var "s"] []))
        (.not (.atom "dev_traffic_signal_shows" [.var "s", .lit "dark"] []))))

/-- g8/g5: a stop sign or a yield sign governs the carrier c. -/
def signGovernsC : Formula :=
  .or (.existsDevice (.lit "stop_sign") "d" (.atom "dev_governs" [.var "d", vC] []))
      (.existsDevice (.lit "yield_sign") "e" (.atom "dev_governs" [.var "e", vC] []))

/-- x occupies c at this observation or at the one before. -/
def onCNowOrBefore : Formula :=
  .or (.atom "rel_occupies" [vX, vC] [])
      (.rises (.not (.atom "rel_occupies" [vX, vC] [])))

/-- Applicability: g1 (exception, lifts_duty: negated): Except when traffic is being controlled by a police officer; g2 (exception, lifts_duty: negated): or a traffic-control signal:; g7 (condition): prior to entering an intersection; g8 (condition): if a stop sign or a yield sign is erected at one or more entrances thereto; g9 (condition): although not a part of a through highway -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i"
    (.and (.rises (.atom "rel_occupies" [vX, vI] []))
      (.existsRegion (.lit "travel_region") "c"
        (.and (.not (.same vC vI))
         (.and onCNowOrBefore
          (.and (.atom "st_lane_enters" [vC, vI] [])
            (.and signGovernsC
              (.and (.not policeControls) (.not signalControls))))))))

/-- Obligation: g5 (obligation): shall stop in obedience to a stop sign or yield in compliance with a yield sign, -/
def obligation : Formula := .rule "NRS_484B_257_1_o1" [("x", "x")]

def rule : Rule :=
  { id := "NRS_484B_257_2_o1"
    laws := ["NRS-484B-257-2"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    purposes := [.deviceInstruction]
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := ["'although' is concessive: the duty arises whether or not the intersection is part of a through highway, so the words impose no condition."]  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_257_2_o1
