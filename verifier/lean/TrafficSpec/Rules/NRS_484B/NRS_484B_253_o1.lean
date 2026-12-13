/-
  NRS_484B_253_o1 — NRS-484B-253

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    t1 (subject): The driver of a vehicle
    t2 (trigger): within an intersection
    t3 (trigger): intending to turn to the left
    t4 (obligation): shall yield
    t5 (standard): the right-of-way
    t6 (condition): to any vehicle approaching from the opposite direction
    t7 (condition): which is within the intersection
    t8 (standard): or so close thereto as to constitute an immediate hazard,
    t9 (exception): but such driver, having so yielded and having given a signal when and as required, may make such left turn
    t10 (sibling): and the drivers of all other vehicles approaching the intersection from the opposite direction shall yield the right-of-way to the vehicle making the left turn.

  Elements (span → atoms, derived):
    t1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    t2: atoms ['rel.occupies', 'st.intersection'], derived []
    t4: atoms ['rel.occupies', 'st.intersection'], derived ['drv.motion.yawing_left']
    t6: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.occupies', 'st.lane_enters', 'st.travel_region', 'st.lane_direction', 'st.intersection'], derived []
    t7: atoms ['rel.occupies', 'st.intersection'], derived []

  How each span is written:
    t1: the class of x is `ru_aggregate x "DEF-NRS-484A-320::vehicle"`; the driver is read through
        the vehicle's controlled motion (the record's observable reading).
    t2: some region i of kind `intersection` with `rel_occupies x i`.
    t3: `intent int.turn_left x i`, read at the judged observation.
    t4: the turn's onset, `rises (rel_occupies x i ∧ drv_motion_yawing_left x [p.yaw_rate_resolution])`:
        x occupies i and yaws left here, and not both at the observation before. The occupancy of i
        places the turning inside the intersection, as the concept's contract leaves to the caller.
        The applicability is t2 ∧ t3 ∧ t4's onset for some intersection i; the obligation, for every
        intersection i so selected (the whole selection written again), forbids an opposite vehicle y
        in conflict.
    t6: y ranges over the scene's road users, `¬ same y x`, `ru_aggregate y` vehicle. x's approach
        carrier c1: a region of kind `travel_region` with `st_lane_enters c1 i` and
        `since (rel_occupies x i) (rel_occupies x c1)` (x has occupied i at every observation since
        one at which it occupied c1). y's carrier c2: `travel_region`, `st_lane_enters c2 i`, its
        `st_lane_direction` dotted with c1's (component products, x and y) below
        `-p.opposite_direction_tolerance`. The carriers are existentially chosen: the duty is owed
        through each, violated where it is violated through any. `travel_region` covers the
        intersection kind too, so c1 and c2 are each written `¬ same _ i`: a carrier entering i is
        never i itself (st.lane_enters' contract), and without it i's absent lane record would leave
        `st_lane_enters i i` unknown in every scene.
    t7: y within i: `rel_occupies y i ∧ since (rel_occupies y i) (rel_occupies y c2)`.
    t8: y on c2 and not yet in i, with `prim_region_gap_along y i c2 < kin_speed y × p.left_turn_critical_gap`
        (a product, never a division by the speed).
    t5: the conflict, `prim_closest_approach_within x y [p.conflict_horizon]` and
        `prim_closest_approach_distance x y [p.conflict_horizon] < p.conflict_clearance`, conjoined
        with (t7 ∨ t8).
    t9: residue, scope none; its meets_duty kind adds nothing to the formula: the duty is judged at
        the onset only, so a turn begun after yielding is compliant by the duty itself.

  No choice beyond the record's: no narrowing is declared.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_253_o1

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pConflictClearance : Term := .param "p.conflict_clearance"
def pConflictHorizon : Term := .param "p.conflict_horizon"
def pLeftTurnCriticalGap : Term := .param "p.left_turn_critical_gap"
def pOppositeDirectionTolerance : Term := .param "p.opposite_direction_tolerance"
def pYawRateResolution : Term := .param "p.yaw_rate_resolution"

def zeroMetres : Term := .lit Q.zero .metre

def vY : Arg := .var "y"
def vI : Arg := .var "i"
def vC1 : Arg := .var "c1"
def vC2 : Arg := .var "c2"

/-- Membership of a road user in the vehicle aggregate (t1, t6). -/
def isVehicle (a : Arg) : Formula := .atom "ru_aggregate" [a, .lit "DEF-NRS-484A-320::vehicle"] []

def occ (a r : Arg) : Formula := .atom "rel_occupies" [a, r] []

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := isVehicle vX

/-- t4: x's left turn within i begins here: x occupies i and yaws left, and not both before. -/
def turnOnset : Formula :=
  .rises (.and (occ vX vI) (.derived "drv_motion_yawing_left" [vX] [pYawRateResolution]))

/-- The selection of i: t2 (x within i), t3 (declared left turn at i), t4 (the turn begins). -/
def selection : Formula :=
  .and (occ vX vI) (.and (.intent "int.turn_left" vX vI) turnOnset)

/-- Applicability: t2, t3 and the onset of t4's turn at some intersection i. -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i" selection

/-- The dot product of the designated directions of c1 and c2. -/
def dirDot : Term :=
  .add (.mul (.measure "st_lane_direction" [vC1, .lit "x"]) (.measure "st_lane_direction" [vC2, .lit "x"]))
       (.mul (.measure "st_lane_direction" [vC1, .lit "y"]) (.measure "st_lane_direction" [vC2, .lit "y"]))

/-- t6: c1 is x's approach carrier into i; c2 enters i with a direction opposite to c1's. -/
def oppositeApproach : Formula :=
  .and (.not (.same vC1 vI))
    (.and (.not (.same vC2 vI))
      (.and (.atom "st_lane_enters" [vC1, vI] [])
        (.and (.since (occ vX vI) (occ vX vC1))
          (.and (.atom "st_lane_enters" [vC2, vI] [])
            (.cmp dirDot .lt (.neg pOppositeDirectionTolerance))))))

/-- t7: y within i, having entered it from c2. -/
def withinIntersection : Formula :=
  .and (occ vY vI) (.since (occ vY vI) (occ vY vC2))

/-- t8: y on c2, not yet in i, closer to i along c2 than its speed times the critical gap. -/
def immediateHazard : Formula :=
  .and (occ vY vC2)
    (.and (.not (occ vY vI))
      (.cmp (.quantity "prim_region_gap_along" [vY, vI, vC2] [])
        .lt (.mul (.measure "kin_speed" [vY]) pLeftTurnCriticalGap)))

/-- t5: the danger of a crash, by the constant-velocity closest-approach check. -/
def conflict : Formula :=
  .and (.derived "prim_closest_approach_within" [vX, vY] [pConflictHorizon])
    (.cmp (.quantity "prim_closest_approach_distance" [vX, vY] [pConflictHorizon]) .lt pConflictClearance)

/-- A vehicle y to which x owes the right-of-way at i. -/
def owedVehicle : Formula :=
  .and (.not (.same vY vX))
    (.and (isVehicle vY)
      (.existsRegion (.lit "travel_region") "c1"
        (.existsRegion (.lit "travel_region") "c2"
          (.and oppositeApproach
            (.and (.or withinIntersection immediateHazard) conflict)))))

/-- Obligation: t4 (shall yield) with t5–t8: at every intersection i of the selection, no
    vehicle approaching from the opposite direction, within i or an immediate hazard, is in
    conflict with x as its turn begins. t9 is a residue (scope none). -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.implies selection (.not (.existsUser "y" owedVehicle)))

def rule : Rule :=
  { id := "NRS_484B_253_o1"
    laws := ["NRS-484B-253"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := ["int.turn_left"]
    facts := []
    operationalizations :=
      [ { standard := "right-of-way (DEF-NRS-484A-210): a vehicle 'approaching under such circumstances of direction, speed and proximity as to give rise to the danger of a crash unless one grants precedence to the other'"
          concepts := ["prim.closest_approach_distance", "prim.closest_approach_within"]
          params := ["p.conflict_horizon", "p.conflict_clearance"]
          convention := "constant-velocity closest-approach conflict check at the onset of the turn: the centres of x and y approach within p.conflict_horizon with centre distance at closest approach below p.conflict_clearance; direction and speed through the extrapolated velocities, proximity through the present positions."
          surrogate := false }
      , { standard := "'so close thereto as to constitute an immediate hazard': a vehicle approaching on its carrier that would reach the intersection within the gap a left-turning vehicle needs to complete its turn"
          concepts := ["kin.speed", "prim.region_gap_along", "rel.occupies", "st.lane_enters"]
          params := ["p.left_turn_critical_gap"]
          convention := "gap-acceptance convention for a left turn from the major street: y, occupying c2 and not yet i, is an immediate hazard where its gap to i along c2's designated direction (prim.region_gap_along y i c2) is below its speed (kin.speed) times p.left_turn_critical_gap (the comparison written as a product, never a division by the speed). The proximity named by 'so close' is read by its degree against the speed."
          surrogate := false } ]
    residues := ["The permission 'may make such left turn' after having yielded and signalled forbids nothing (no 'only' confines the turn to it), and it permits only what this duty already allows: the duty is judged at the onset of the left turn, so a turn begun after yielding is compliant whether or not this span holds, and a turn without the signal is judged by the signal rules, not by this yield. The duty is the same whether or not its words hold; NRS_484B_253_o2 carries them as the condition of the other drivers' duty."]  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_253_o1
