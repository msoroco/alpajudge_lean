/-
  NRS_484B_257_2_o2 — NRS-484B-257-2

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    g1 (exception): Except when traffic is being controlled by a police officer
    g2 (exception): or a traffic-control signal:
    g3 (boilerplate): 2.
    g4 (subject): The driver of a vehicle
    g5 (sibling): shall stop in obedience to a stop sign or yield in compliance with a yield sign,
    g6 (sibling): in compliance with the manner prescribed in subsection 1 [NRS-484B-257-1],
    g7 (sibling): prior to entering an intersection
    g8 (condition): if a stop sign or a yield sign is erected at one or more entrances thereto
    g9 (condition): although not a part of a through highway
    h1 (standard): and shall proceed cautiously, yielding
    h2 (obligation): to vehicles not so obligated to stop or yield and which are within the intersection
    h4 (standard): or approaching so closely as to constitute an immediate hazard during the time such driver is moving across or within the intersection.

  Elements (span → atoms, derived):
    g1: atoms ['dev.human_direction', 'dev.governs', 'ru.aggregate=DEF-NRS-484A-285::traffic', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived []
    g2: atoms ['dev.traffic_signal', 'dev.governs', 'dev.inoperative'], derived []
    g4: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    g8: atoms ['dev.stop_sign', 'dev.yield_sign', 'dev.governs', 'st.lane_enters', 'st.travel_region', 'rel.occupies', 'st.intersection'], derived []
    h2: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'dev.stop_sign', 'dev.yield_sign', 'dev.governs', 'st.lane_enters', 'st.travel_region', 'rel.occupies'], derived []

  How each span is written:
    g4: the class of x is `ru_aggregate x "DEF-NRS-484A-320::vehicle"`.
    g8: `entry i` — at the entry t, `rises (rel_occupies x i)`, from a travel region c other than
        i with `st_lane_enters c i` that a stop sign or a yield sign governs (an `existsDevice` of
        kind `stop_sign` / `yield_sign` with `dev_governs d c`); "x occupying c at t or at the
        observation before" is `rel_occupies x c ∨ rises (¬ rel_occupies x c)` (the latter is
        "not at t, but at the observation before"), so the disjunction is exactly the record's.
    g1: `ru_aggregate x "DEF-NRS-484A-285::traffic"` ∧ some `human_direction` device of role
        `police_officer` governing c or i; negated inside `entry` (it speaks of the selected
        carrier and intersection, rule 3c), so it is part of the selection at t.
    g2: some `traffic_signal` device with `dev_inoperative` false governing c or i; negated inside
        `entry` likewise.
    Applicability: some intersection i that x occupies now and has occupied continuously since
        `entry i` (`since (rel_occupies x i) (entry i)`).
    h1 (limb A): at every judged instant, no road user y other than x with
        `prim_closest_approach_within x y h` and `prim_closest_approach_distance x y h` below
        `p.conflict_clearance`. At the entry instant this also carries the yielding of h2 to
        unobligated vehicles within i (the record writes no separate limb).
    h2/h4 (limb B): for every intersection i x occupies, the entry into i that the continuous
        occupancy reaches back to (the whole selection `entry i` again) is not one at which a
        vehicle y other than x, on a travel region c_y other than i with `st_lane_enters c_y i`
        governed by no stop sign and no yield sign, occupies c_y and not i with
        `prim_region_gap_along y i c_y` below `kin_speed y · p.minor_entry_critical_gap`.
    g9: residue (concessive); g3, g5–g7: not this node's duty.
  No choice beyond the record's was needed: no narrowing is declared.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_257_2_o2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pConflictClearance : Term := .param "p.conflict_clearance"
def pConflictHorizon : Term := .param "p.conflict_horizon"
def pMinorEntryCriticalGap : Term := .param "p.minor_entry_critical_gap"

def zeroMetres : Term := .lit Q.zero .metre

/-- A road user `u` occupies region `r`. -/
def occ (u r : String) : Formula := .atom "rel_occupies" [.var u, .var r] []

/-- Device `d` governs region `r`. -/
def gov (d r : String) : Formula := .atom "dev_governs" [.var d, .var r] []

/-- g8 / h2: a stop sign or a yield sign governs carrier `r` (device variables `ds`, `dy`). -/
def signGoverned (r ds dy : String) : Formula :=
  .or (.existsDevice (.lit "stop_sign") ds (gov ds r))
      (.existsDevice (.lit "yield_sign") dy (gov dy r))

/-- g1: x's traffic is controlled by a police officer at carrier `c` or intersection `i`. -/
def policeControls (c i : String) : Formula :=
  .and (.atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-285::traffic"] [])
    (.existsDevice (.lit "human_direction") "h"
      (.and (.atom "dev_human_direction_role" [.var "h", .lit "police_officer"] [])
            (.or (gov "h" c) (gov "h" i))))

/-- g2: an operating traffic-control signal governs carrier `c` or intersection `i`. -/
def signalControls (c i : String) : Formula :=
  .existsDevice (.lit "traffic_signal") "s"
    (.and (.not (.atom "dev_inoperative" [.var "s"] []))
          (.or (gov "s" c) (gov "s" i)))

/-- g8 with g1, g2: x enters intersection `i` here, from a stop- or yield-governed approach carrier
    `c` it occupies here or occupied at the observation before, neither exception holding at `c` or
    `i`. -/
def entry (i : String) : Formula :=
  .and (.rises (occ "x" i))
    (.existsRegion (.lit "travel_region") "c"
      (.and (.not (.same (.var "c") (.var i)))
      (.and (.atom "st_lane_enters" [.var "c", .var i] [])
      (.and (.or (occ "x" "c") (.rises (.not (occ "x" "c"))))
      (.and (signGoverned "c" "ds" "dy")
      (.and (.not (policeControls "c" i))
            (.not (signalControls "c" i))))))))

/-- x occupies `i` and has occupied it continuously since a selected entry into it. -/
def inSinceEntry (i : String) : Formula :=
  .and (occ "x" i) (.since (occ "x" i) (entry i))

/-- h1: road user `y` is in predicted conflict with x. -/
def conflict (y : String) : Formula :=
  .and (.derived "prim_closest_approach_within" [vX, .var y] [pConflictHorizon])
       (.cmp (.quantity "prim_closest_approach_distance" [vX, .var y] [pConflictHorizon])
             .lt pConflictClearance)

/-- h2/h4: an unobligated vehicle approaching `i` so closely as to be an immediate hazard. -/
def hazard (i : String) : Formula :=
  .existsUser "y"
    (.and (.not (.same (.var "y") vX))
    (.and (.atom "ru_aggregate" [.var "y", .lit "DEF-NRS-484A-320::vehicle"] [])
      (.existsRegion (.lit "travel_region") "cy"
        (.and (.not (.same (.var "cy") (.var i)))
        (.and (.atom "st_lane_enters" [.var "cy", .var i] [])
        (.and (.not (signGoverned "cy" "dsy" "dyy"))
        (.and (occ "y" "cy")
        (.and (.not (occ "y" i))
              (.cmp (.quantity "prim_region_gap_along" [.var "y", .var i, .var "cy"] [])
                    .lt (.mul (.measure "kin_speed" [.var "y"]) pMinorEntryCriticalGap))))))))))

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- Applicability: g1 (exception, lifts_duty: negated): Except when traffic is being controlled by a police officer; g2 (exception, lifts_duty: negated): or a traffic-control signal:; g8 (condition): if a stop sign or a yield sign is erected at one or more entrances thereto; g9 (condition): although not a part of a through highway -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i" (inSinceEntry "i")

/-- Limb A (h1, with h2 at the entry instant). -/
def limbA : Formula :=
  .forallUser "y" (.implies (.not (.same (.var "y") vX)) (.not (conflict "y")))

/-- Limb B (h2, h4): at every selected intersection, the entry was not made with an unobligated
    vehicle approaching within the critical gap. -/
def limbB : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.implies (occ "x" "i")
      (.not (.since (occ "x" "i") (.and (entry "i") (hazard "i")))))

/-- Obligation: h1 (standard): and shall proceed cautiously, yielding; h2 (obligation): to vehicles not so obligated to stop or yield and which are within the intersection; h4 (standard): or approaching so closely as to constitute an immediate hazard during the time such driver is moving across or within the intersection. -/
def obligation : Formula := .and limbA limbB

def rule : Rule :=
  { id := "NRS_484B_257_2_o2"
    laws := ["NRS-484B-257-2"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "proceed cautiously, yielding"
          concepts := ["prim.closest_approach_distance", "prim.closest_approach_within"]
          params := ["p.conflict_horizon", "p.conflict_clearance"]
          convention := "Time-to-collision conflict convention: a road user whose constant-velocity closest approach to x falls within p.conflict_horizon at a predicted centre distance below p.conflict_clearance is in conflict with x. Cautious proceeding: at every observation at which x is in i since its entry, the entry instant included, x is in no such conflict with any road user. Yielding to an unobligated vehicle within i: x does not enter i while that vehicle is in such a conflict with it, which the same test at the entry instant decides."
          surrogate := false }
      , { standard := "approaching so closely as to constitute an immediate hazard during the time such driver is moving across or within the intersection"
          concepts := ["kin.speed", "prim.region_gap_along", "rel.occupies", "st.lane_enters"]
          params := ["p.minor_entry_critical_gap"]
          convention := "Gap-acceptance convention: an unobligated vehicle y on its approach carrier c_y, not yet in i, is an immediate hazard during x's crossing where its gap to i along c_y (prim.region_gap_along(y, i, c_y)) is below its speed (kin.speed) times the critical gap a minor-road entry needs; the measured speed enters the bound."
          surrogate := false } ]
    residues := ["'although' is concessive: the duty arises whether or not the intersection is part of a through highway, so the words impose no condition."]  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_257_2_o2
