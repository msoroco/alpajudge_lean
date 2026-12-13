/-
  NRS_484B_253_o2 — NRS-484B-253

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    u1 (condition): The driver of a vehicle
    u2 (condition): within an intersection
    u3 (condition): intending to turn to the left
    u4 (sibling): shall yield the right-of-way to any vehicle approaching from the opposite direction which is within the intersection
    u5 (standard): or so close thereto as to constitute an immediate hazard,
    u6 (condition): but such driver, having so yielded
    u7 (condition): and having given a signal
    u8 (condition): when and as required,
    u9 (condition): may make such left turn
    u10 (subject): and the drivers of all other vehicles
    u11 (trigger): approaching the intersection from the opposite direction
    u12 (obligation): shall yield
    u13 (standard): the right-of-way
    u14 (condition): to the vehicle making the left turn.

  Elements (span → atoms, derived):
    u1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    u2: atoms ['rel.occupies', 'st.intersection'], derived []
    u3: atoms ['rel.occupies', 'st.intersection'], derived ['drv.motion.yawing_left', 'drv.motion.turned_left_since_entering']
    u6: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.occupies', 'st.intersection', 'st.lane_enters', 'st.travel_region', 'st.lane_direction', 'prim.closest_approach_within', 'prim.closest_approach_distance'], derived ['drv.motion.yawing_left', 'drv.motion.turned_left_since_entering']
    u7: atoms ['sig.turn_indicator', 'sig.hand_signal', 'rel.occupies', 'st.travel_region', 'st.intersection'], derived []
    u9: atoms ['rel.occupies', 'st.intersection'], derived ['drv.motion.yawing_left', 'drv.motion.turned_left_since_entering']
    u10: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    u11: atoms ['rel.occupies', 'st.intersection', 'st.lane_enters', 'st.travel_region', 'st.lane_direction'], derived []
    u12: atoms ['rel.occupies', 'st.intersection'], derived []
    u14: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.occupies', 'st.intersection'], derived ['drv.motion.yawing_left', 'drv.motion.turned_left_since_entering']

  Compositions (span → node, as, map):
    u8: NRS_484B_413_2 as compliance map {'x': 'y'}

  How each is written:
    u1, u10, u14: `ru_aggregate` with DEF-NRS-484A-320::vehicle, for x (its class) and for y.
    u2, u3, u9, u14: `makingLeftTurn` — y occupies i and `drv_motion_yawing_left y` (p.yaw_rate_resolution)
      or `drv_motion_turned_left_since_entering y i` (p.turn_heading_change_min,
      p.heading_since_step_carla_scene_graph). i ranges over the `intersection` structures.
    u11, u12: x's footprint overlaps i and did not at the observation before (`rises`), while it
      overlaps c2 (a `travel_region`) with `st_lane_enters c2 i`; c2's `st_lane_direction` has a dot
      product with c1's below -p.opposite_direction_tolerance.
    (b): y entered i from c1 (`st_lane_enters c1 i`, `since (occ y i) (occ y c1)`).
    u6 (with u4, u5, u13): `since makingLeftTurn (onset ∧ no vehicle owed the yield)`, the onset being
      `rises (occ y i ∧ yawing_left y)`; a vehicle z ≠ y approaching i through c3 (`st_lane_enters c3 i`,
      direction opposite c1's) is owed it where it is within i (`occ z i ∧ since (occ z i) (occ z c3)`)
      or on c3 and not in i with `prim_region_gap_along z i c3 < kin_speed z * p.left_turn_critical_gap`
      (u5's operationalization), and in the closest-approach conflict with y (u13's).
    u7: `since (occ y c1 ∨ occ y i) ((turn indicator left ∨ hand signal left) ∧ (occ y c1 ∨ occ y i))`.
    u8: `.rule "NRS_484B_413_2" [("x","y")]` here and at every observation since y last began to
      occupy c1 (`since rule (rises (occ y c1) ∧ rule)`).
    Obligation: for every i, c2, y of the whole selection (the same `selection` formula, rebound),
      not the closest-approach conflict of x and y (p.conflict_horizon, p.conflict_clearance).
  Choices the record left open: every carrier variable (c1, c2, c3) carries `¬ same <carrier> i`
  beside `st_lane_enters <carrier> i`. It is entailed by the relation (an intersection is no
  approach carrier of itself) and removes no situation; it only keeps the intersection, which a
  `travel_region` quantifier also ranges over and on which `st_lane_enters` is unrecorded, from
  turning a decided verdict unknown.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_253_o2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pConflictClearance : Term := .param "p.conflict_clearance"
def pConflictHorizon : Term := .param "p.conflict_horizon"
def pHeadingSinceStepCarlaSceneGraph : Term := .param "p.heading_since_step_carla_scene_graph"
def pLeftTurnCriticalGap : Term := .param "p.left_turn_critical_gap"
def pOppositeDirectionTolerance : Term := .param "p.opposite_direction_tolerance"
def pTurnHeadingChangeMin : Term := .param "p.turn_heading_change_min"
def pYawRateResolution : Term := .param "p.yaw_rate_resolution"

def zeroMetres : Term := .lit Q.zero .metre

/-- The variables the formulas quantify: the intersection `i`, x's approach carrier `c2`, the
    turning vehicle `y` and its approach carrier `c1`, and, at the onset of y's turn, a vehicle
    `z` approaching through a carrier `c3`. -/
def vY : Arg := .var "y"
def vZ : Arg := .var "z"
def vI : Arg := .var "i"
def vC1 : Arg := .var "c1"
def vC2 : Arg := .var "c2"
def vC3 : Arg := .var "c3"

def kIntersection : Arg := .lit "intersection"
def kTravelRegion : Arg := .lit "travel_region"

/-- u1, u10, u14: membership of the admitted aggregate DEF-NRS-484A-320::vehicle. -/
def isVehicle (v : Arg) : Formula := .atom "ru_aggregate" [v, .lit "DEF-NRS-484A-320::vehicle"] []

def occ (u r : Arg) : Formula := .atom "rel_occupies" [u, r] []

/-- st.lane_enters: carrier `c` is an approach to intersection `r`. -/
def enters (c r : Arg) : Formula := .atom "st_lane_enters" [c, r] []

/-- The designated directions of two carriers are opposite: their dot product (st.lane_direction,
    read normalised) is below the negative of p.opposite_direction_tolerance. -/
def opposite (a b : Arg) : Formula :=
  .cmp (.add (.mul (.measure "st_lane_direction" [a, .lit "x"]) (.measure "st_lane_direction" [b, .lit "x"]))
             (.mul (.measure "st_lane_direction" [a, .lit "y"]) (.measure "st_lane_direction" [b, .lit "y"])))
       .lt (.neg pOppositeDirectionTolerance)

/-- u13 (right-of-way, DEF-NRS-484A-210): the constant-velocity closest-approach conflict check. -/
def conflict (a b : Arg) : Formula :=
  .and (.derived "prim_closest_approach_within" [a, b] [pConflictHorizon])
       (.cmp (.quantity "prim_closest_approach_distance" [a, b] [pConflictHorizon]) .lt pConflictClearance)

def yawingLeft (u : Arg) : Formula := .derived "drv_motion_yawing_left" [u] [pYawRateResolution]

def turnedLeftSinceEntering (u r : Arg) : Formula :=
  .derived "drv_motion_turned_left_since_entering" [u, r] [pTurnHeadingChangeMin, pHeadingSinceStepCarlaSceneGraph]

/-- u3, u9, u14: y is making the left turn within i: it occupies i and yaws left or has turned
    left since it entered i. -/
def makingLeftTurn : Formula :=
  .and (occ vY vI) (.or (yawingLeft vY) (turnedLeftSinceEntering vY vI))

/-- u6: the onset of y's left turn within i — y occupies i and yaws left, not both at the
    observation before. -/
def turnOnset : Formula := .rises (.and (occ vY vI) (yawingLeft vY))

/-- u5: z, on c3 and not yet in i, would reach i within the critical gap: its gap to i along c3
    is below its speed times p.left_turn_critical_gap (a product, never a ratio). -/
def immediateHazard : Formula :=
  .and (occ vZ vC3)
    (.and (.not (occ vZ vI))
      (.cmp (.quantity "prim_region_gap_along" [vZ, vI, vC3] []) .lt
            (.mul (.measure "kin_speed" [vZ]) pLeftTurnCriticalGap)))

/-- u4 (carried by u6): z is within i, having occupied i at every observation since one at which
    it occupied its approach carrier c3. -/
def withinIntersection : Formula :=
  .and (occ vZ vI) (.since (occ vZ vI) (occ vZ vC3))

/-- u6 with u4, u5, u13: no vehicle z other than y, approaching i from the direction opposite y's
    (through a carrier c3 entering i), within i or an immediate hazard, is in a predicted conflict
    with y. Read at the onset of y's turn. -/
def noVehicleToYieldTo : Formula :=
  .not (.existsUser "z"
    (.and (.not (.same vZ vY))
      (.and (isVehicle vZ)
        (.existsRegion kTravelRegion "c3"
          (.and (.not (.same vC3 vI))
            (.and (enters vC3 vI)
              (.and (opposite vC3 vC1)
                (.and (.or withinIntersection immediateHazard)
                      (conflict vY vZ)))))))))

/-- u6 'having so yielded': y has been making the left turn within i at every observation since
    one at which the turn began and no vehicle was owed the yield. -/
def havingYielded : Formula := .since makingLeftTurn (.and turnOnset noVehicleToYieldTo)

/-- u7 'having given a signal': a left turn indicator or a left hand signal at some observation
    at which y occupied c1 or i, y having occupied c1 or i at every observation since. -/
def onApproachOrIn : Formula := .or (occ vY vC1) (occ vY vI)
def havingSignalled : Formula :=
  .since onApproachOrIn
    (.and (.or (.atom "sig_turn_indicator" [vY, .lit "left"] []) (.atom "sig_hand_signal" [vY, .lit "left"] []))
          onApproachOrIn)

/-- u8 'when and as required': NRS_484B_413_2 (its x mapped to y) complied with here and at every
    observation since y last began to occupy c1. -/
def compliant413 : Formula := .rule "NRS_484B_413_2" [("x", "y")]
def signalAsRequired : Formula := .since compliant413 (.and (.rises (occ vY vC1)) compliant413)

/-- u11 with (b): y entered i from c1 (an approach carrier of i, y having occupied i at every
    observation since one at which it occupied c1), and c1's direction is opposite c2's. -/
def turnerFromOpposite : Formula :=
  .and (.not (.same vC1 vI))
    (.and (enters vC1 vI)
      (.and (.since (occ vY vI) (occ vY vC1))
            (opposite vC1 vC2)))

/-- The whole selection of the applicability, with `i`, `c2` and `y` free: x enters i on its
    approach c2 (u11, u12), and y, a vehicle other than x, is making the left turn within i
    (u1–u3, u9, u14), entered from the opposite approach c1, having yielded (u6), signalled (u7)
    as required (u8). -/
def selection : Formula :=
  .and (.rises (occ vX vI))
    (.and (occ vX vC2)
      (.and (.not (.same vC2 vI))
        (.and (enters vC2 vI)
          (.and (.not (.same vX vY))
            (.and (isVehicle vY)
              (.and makingLeftTurn
                (.existsRegion kTravelRegion "c1"
                  (.and turnerFromOpposite
                    (.and havingYielded
                      (.and havingSignalled signalAsRequired))))))))))

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := isVehicle vX

/-- Applicability: u1 (condition): The driver of a vehicle; u2 (condition): within an intersection; u3 (condition): intending to turn to the left; u6 (condition): but such driver, having so yielded; u7 (condition): and having given a signal; u8 (condition): when and as required,; u9 (condition): may make such left turn; u11 (trigger): approaching the intersection from the opposite direction; u14 (condition): to the vehicle making the left turn. -/
def applicability : Formula :=
  .existsRegion kIntersection "i" (.existsRegion kTravelRegion "c2" (.existsUser "y" selection))

/-- Obligation: u5 (standard): or so close thereto as to constitute an immediate hazard,; u12 (obligation): shall yield; u13 (standard): the right-of-way -/
def obligation : Formula :=
  .forallRegion kIntersection "i" (.forallRegion kTravelRegion "c2" (.forallUser "y"
    (.implies selection (.not (conflict vX vY)))))

def rule : Rule :=
  { id := "NRS_484B_253_o2"
    laws := ["NRS-484B-253"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "'so close thereto as to constitute an immediate hazard' (the referent of 'having so yielded'): a vehicle on its approach that would reach the intersection within the gap a left-turning vehicle needs"
          concepts := ["kin.speed", "prim.region_gap_along", "rel.occupies", "st.lane_enters"]
          params := ["p.left_turn_critical_gap"]
          convention := "gap-acceptance convention for a left turn from the major street: at the onset of y's turn, an opposite vehicle z occupying its carrier c3 and not yet i is an immediate hazard where prim.region_gap_along z i c3 is below kin.speed of z times p.left_turn_critical_gap (written as a product)."
          surrogate := false }
      , { standard := "right-of-way (DEF-NRS-484A-210): a vehicle 'approaching under such circumstances of direction, speed and proximity as to give rise to the danger of a crash unless one grants precedence to the other'"
          concepts := ["prim.closest_approach_distance", "prim.closest_approach_within"]
          params := ["p.conflict_horizon", "p.conflict_clearance"]
          convention := "constant-velocity closest-approach conflict check: the centres of x and y approach within p.conflict_horizon with centre distance at closest approach below p.conflict_clearance; direction and speed through the extrapolated velocities, proximity through the present positions."
          surrogate := false } ]
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_253_o2
