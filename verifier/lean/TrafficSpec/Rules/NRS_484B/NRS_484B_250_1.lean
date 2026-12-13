/-
  NRS_484B_250_1 — NRS-484B-250-1

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (boilerplate): 1.
    s2 (subject): The driver of a vehicle
    s3 (trigger): approaching an intersection
    s4 (obligation): shall yield
    s5 (standard): the right-of-way
    s6 (condition): to a vehicle
    s7 (condition): which has entered the intersection
    s8 (condition): from a different highway.
    s9 (boilerplate): 5.
    s10 (reference): Except as otherwise provided in subsection 4 [NRS-484B-250-4],
    s11 (exception): this section does not apply at intersections controlled by official traffic-control devices
    s12 (exception): or to vehicles approaching each other from opposite directions,
    s13 (exception): when the driver of one of the vehicles
    s14 (exception): is intending to
    s15 (exception): or is making a left turn.

  Elements (span → atoms, derived):
    s2: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s3: atoms ['rel.occupies', 'st.intersection', 'st.lane_enters', 'st.lane', 'st.roadway', 'st.shoulder', 'st.bicycle_lane_or_path'], derived []
    s4: atoms ['rel.occupies', 'st.intersection'], derived []
    s6: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s7: atoms ['rel.occupies', 'st.intersection', 'st.lane_enters', 'st.lane', 'st.roadway', 'st.shoulder', 'st.bicycle_lane_or_path'], derived []
    s8: atoms ['st.on_way', 'st.highway', 'st.lane', 'st.roadway', 'st.shoulder', 'st.bicycle_lane_or_path'], derived []
    s11: atoms ['dev.governs', 'dev.traffic_signal', 'dev.stop_sign', 'dev.yield_sign', 'st.intersection', 'st.lane_enters', 'st.lane', 'st.roadway', 'st.shoulder', 'st.bicycle_lane_or_path'], derived []
    s12: atoms ['st.lane_direction', 'st.lane_enters', 'st.lane', 'st.roadway', 'st.shoulder', 'st.bicycle_lane_or_path', 'rel.occupies', 'st.intersection', 'ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s13: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s14: atoms ['sig.turn_indicator', 'sig.hand_signal'], derived []
    s15: atoms ['rel.occupies', 'st.intersection'], derived ['drv.motion.yawing_left', 'drv.motion.turned_left_since_entering']

  No effect (span → node, reason; no formula reads it, its witnesses evaluate it beside this rule):
    s10: NRS_484B_250_4_o1 disjoint map {'x': 'x'} — witnesses no_effect_1_target, no_effect_1_node
    s10: NRS_484B_250_4_o2 disjoint map {'x': 'x'} — witnesses no_effect_2_target, no_effect_2_node

  How each span is written (no reading of the coder's own; `narrowings` is empty):
    s2: class of x — ru_aggregate x "DEF-NRS-484A-320::vehicle".
    s3/s4: some intersection i (existsRegion intersection) with `rises (rel_occupies x i)` — the
      judged observation is x's entry — and a carrier c1 x occupies with st_lane_enters c1 i;
      carriers range over lane, roadway, shoulder and bicycle_lane_or_path, one quantifier per
      kind joined by or (forall/and in the obligation).
    s5: conflict = prim_closest_approach_within x y h ∧ prim_closest_approach_distance x y h <
      p.conflict_clearance, h = p.conflict_horizon; the obligation is its negation.
    s6: some road user y, `not (same y x)`, ru_aggregate y vehicle, rel_occupies y i.
    s7: a carrier c2 with st_lane_enters c2 i and `since (rel_occupies y i) (rel_occupies y c2)`.
    s8: `not (existsRegion highway h (st_on_way c1 h ∧ st_on_way c2 h))`.
    s11: not controlled — no device of kind traffic_signal, stop_sign or yield_sign with
      dev_governs d i, or dev_governs d c for a carrier c with st_lane_enters c i.
    s12: dot product of st_lane_direction c1 and c2 (components "x", "y") below
      −p.opposite_direction_tolerance.
    s13–s15: some road user v that is x or y (`same`) with sig_turn_indicator v left, or
      sig_hand_signal v left, or (rel_occupies v i ∧ (drv_motion_yawing_left v ∨
      drv_motion_turned_left_since_entering v i)). s12 ∧ (s13–s15), negated, sits inside the y/c2
      selection.
    Obligation: for every i, c1, y selected as in the applicability — the whole selection,
      the control exception (it speaks of i) and the pair exception (it speaks of c1, c2 and y)
      included — no conflict (rule 3c).

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_250_1

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pConflictClearance : Term := .param "p.conflict_clearance"
def pConflictHorizon : Term := .param "p.conflict_horizon"
def pHeadingSinceStepCarlaSceneGraph : Term := .param "p.heading_since_step_carla_scene_graph"
def pOppositeDirectionTolerance : Term := .param "p.opposite_direction_tolerance"
def pTurnHeadingChangeMin : Term := .param "p.turn_heading_change_min"
def pYawRateResolution : Term := .param "p.yaw_rate_resolution"

def zeroMetres : Term := .lit Q.zero .metre

/-- s2, s6, s12, s13: membership of the admitted aggregate DEF-NRS-484A-320::vehicle. -/
def vehicle (u : String) : Formula :=
  .atom "ru_aggregate" [.var u, .lit "DEF-NRS-484A-320::vehicle"] []

/-- rel.occupies: road user `u`'s footprint overlaps region `r`. -/
def occ (u r : String) : Formula := .atom "rel_occupies" [.var u, .var r] []

/-- st.lane_enters: carrier `c`'s entrance end is intersection `i`. -/
def enters (c i : String) : Formula := .atom "st_lane_enters" [.var c, .var i] []

/-- st.on_way: structure `r` lies on highway `h`. -/
def onWay (r h : String) : Formula := .atom "st_on_way" [.var r, .var h] []

/-- Some carrier `v` st.lane_enters admits — st.lane, st.roadway, st.shoulder or
    st.bicycle_lane_or_path — satisfying `φ`: one quantifier per kind, joined by or. -/
def existsCarrier (v : String) (φ : Formula) : Formula :=
  .or (.existsRegion (.lit "lane") v φ)
    (.or (.existsRegion (.lit "roadway") v φ)
      (.or (.existsRegion (.lit "shoulder") v φ)
        (.existsRegion (.lit "bicycle_lane_or_path") v φ)))

/-- Every carrier `v` of those kinds satisfies `φ`. -/
def forallCarrier (v : String) (φ : Formula) : Formula :=
  .and (.forallRegion (.lit "lane") v φ)
    (.and (.forallRegion (.lit "roadway") v φ)
      (.and (.forallRegion (.lit "shoulder") v φ)
        (.forallRegion (.lit "bicycle_lane_or_path") v φ)))

/-- s11: a device of kind `k` governs the intersection `i` itself, or a carrier `c` entering it. -/
def controlledBy (k : String) : Formula :=
  .existsDevice (.lit k) "d"
    (.or (.atom "dev_governs" [.var "d", .var "i"] [])
      (existsCarrier "c" (.and (enters "c" "i") (.atom "dev_governs" [.var "d", .var "c"] []))))

/-- s11: `i` is controlled by an official traffic-control device (signal, stop sign, yield sign). -/
def controlled : Formula :=
  .or (controlledBy "traffic_signal") (.or (controlledBy "stop_sign") (controlledBy "yield_sign"))

/-- s12: the designated directions of the approach carriers `c1` and `c2` are opposed: their
    (normalised) dot product below the negative of the tolerance. -/
def dirc (c k : String) : Term := .measure "st_lane_direction" [.var c, .lit k]
def oppositeDirections : Formula :=
  .cmp (.add (.mul (dirc "c1" "x") (dirc "c2" "x")) (.mul (dirc "c1" "y") (dirc "c2" "y")))
    .lt (.neg pOppositeDirectionTolerance)

/-- s14, s15: vehicle `v` is intending to make a left turn (left indicator or left hand signal)
    or is making one (it occupies `i` and yaws left, or has turned left since entering `i`). -/
def leftTurnOf (v : String) : Formula :=
  .or (.atom "sig_turn_indicator" [.var v, .lit "left"] [])
    (.or (.atom "sig_hand_signal" [.var v, .lit "left"] [])
      (.and (occ v "i")
        (.or (.derived "drv_motion_yawing_left" [.var v] [pYawRateResolution])
          (.derived "drv_motion_turned_left_since_entering" [.var v, .var "i"]
            [pTurnHeadingChangeMin, pHeadingSinceStepCarlaSceneGraph]))))

/-- s13: one of the two vehicles, `x` or `y`. -/
def oneTurningLeft : Formula :=
  .existsUser "v" (.and (.or (.same (.var "v") vX) (.same (.var "v") (.var "y"))) (leftTurnOf "v"))

/-- s7, s8, s12–s15: `y` has entered `i` from a carrier `c2` entering `i` that shares no highway
    with `c1`, and the pair is not excepted (opposite directions while one turns left). -/
def enteredFromDifferentHighway : Formula :=
  existsCarrier "c2"
    (.and (enters "c2" "i")
      (.and (.since (occ "y" "i") (occ "y" "c2"))
        (.and (.not (.existsRegion (.lit "highway") "h" (.and (onWay "c1" "h") (onWay "c2" "h"))))
          (.not (.and oppositeDirections oneTurningLeft)))))

/-- s6, s7: another vehicle `y`, within `i`, entered from a different highway, not excepted. -/
def otherVehicle : Formula :=
  .and (.not (.same (.var "y") vX))
    (.and (vehicle "y") (.and (occ "y" "i") enteredFromDifferentHighway))

/-- s3, s4: `x` enters `i` (occupancy rising) at an uncontrolled intersection. -/
def entersUncontrolled : Formula := .and (.rises (occ "x" "i")) (.not controlled)

/-- s3: `x` overlaps an approach carrier `c1` of `i`. -/
def onApproach : Formula := .and (occ "x" "c1") (enters "c1" "i")

/-- s5: the danger of a crash with `y`: closest approach within the horizon, below the clearance. -/
def conflict : Formula :=
  .and (.derived "prim_closest_approach_within" [vX, .var "y"] [pConflictHorizon])
    (.cmp (.quantity "prim_closest_approach_distance" [vX, .var "y"] [pConflictHorizon])
      .lt pConflictClearance)

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := vehicle "x"

/-- Applicability: s3 (trigger): approaching an intersection; s6 (condition): to a vehicle; s7 (condition): which has entered the intersection; s8 (condition): from a different highway.; s11 (exception, lifts_duty: negated): this section does not apply at intersections controlled by official traffic-control devices; s12 (exception, lifts_duty: negated): or to vehicles approaching each other from opposite directions,; s13 (exception, lifts_duty: negated): when the driver of one of the vehicles; s14 (exception, lifts_duty: negated): is intending to; s15 (exception, lifts_duty: negated): or is making a left turn. -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i"
    (.and entersUncontrolled
      (existsCarrier "c1" (.and onApproach (.existsUser "y" otherVehicle))))

/-- Obligation: s4 (obligation): shall yield; s5 (standard): the right-of-way. The whole selection
    of `i`, `c1` and `y` is written again (rule 3c). -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.implies entersUncontrolled
      (forallCarrier "c1"
        (.implies onApproach
          (.forallUser "y" (.implies otherVehicle (.not conflict))))))

def rule : Rule :=
  { id := "NRS_484B_250_1"
    laws := ["NRS-484B-250-1"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "right-of-way (DEF-NRS-484A-210): another vehicle 'approaching under such circumstances of direction, speed and proximity as to give rise to the danger of a crash unless one grants precedence to the other'"
          concepts := ["prim.closest_approach_distance", "prim.closest_approach_within"]
          params := ["p.conflict_horizon", "p.conflict_clearance"]
          convention := "constant-velocity closest-approach conflict check: the danger of a crash exists where the centres of x and y approach each other within the prediction horizon p.conflict_horizon and the centre distance at that closest approach is below p.conflict_clearance (about one passenger-car length). Direction and speed enter through the velocities the prediction extrapolates, proximity through the present positions, so each factor is read by its degree."
          surrogate := false } ]
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_250_1
