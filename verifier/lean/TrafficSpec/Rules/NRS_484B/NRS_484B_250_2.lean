/-
  NRS_484B_250_2 — NRS-484B-250-2

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    r1 (boilerplate): 2.
    r2 (trigger): When two vehicles
    r3 (trigger): enter an intersection
    r4 (condition): from different highways
    r5 (standard): at approximately the same time,
    r6 (subject): the driver of the vehicle on the left
    r7 (obligation): shall yield
    r8 (standard): the right-of-way
    r9 (condition): to the vehicle on the right.
    r10 (boilerplate): 5.
    r11 (reference): Except as otherwise provided in subsection 4 [NRS-484B-250-4],
    r12 (exception): this section does not apply at intersections controlled by official traffic-control devices
    r13 (exception): or to vehicles approaching each other from opposite directions,
    r14 (exception): when the driver of one of the vehicles
    r15 (exception): is intending to
    r16 (exception): or is making a left turn.

  Elements (span → atoms, derived):
    r2: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    r3: atoms ['rel.occupies', 'st.intersection', 'st.lane_enters', 'st.travel_region'], derived []
    r4: atoms ['st.on_way', 'st.highway', 'st.travel_region'], derived []
    r6: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.bearing'], derived []
    r7: atoms ['rel.occupies', 'st.intersection'], derived []
    r9: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.bearing'], derived []
    r12: atoms ['dev.governs', 'dev.traffic_signal', 'dev.stop_sign', 'dev.yield_sign', 'st.intersection', 'st.lane_enters', 'st.travel_region'], derived []
    r13: atoms ['st.lane_direction', 'st.lane_enters', 'st.travel_region', 'rel.occupies', 'st.intersection', 'ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    r14: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    r15: atoms ['sig.turn_indicator', 'sig.hand_signal'], derived []
    r16: atoms ['rel.occupies', 'st.intersection'], derived ['drv.motion.yawing_left', 'drv.motion.turned_left_since_entering']

  No effect (span → node, reason; no formula reads it, its witnesses evaluate it beside this rule):
    r11: NRS_484B_250_4_o1 disjoint map {'x': 'x'} — witnesses no_effect_1_target, no_effect_1_node
    r11: NRS_484B_250_4_o2 disjoint map {'x': 'x'} — witnesses no_effect_2_target, no_effect_2_node

  How each is written:
    r2/r14: x (class) and a quantified road user y, `not (same y x)`, each `ru_aggregate` of
      DEF-NRS-484A-320::vehicle.
    r3/r7: x's entry is `rises (rel_occupies x i)` at the judged observation, i an intersection,
      while x occupies a travel region c1 with `st_lane_enters c1 i`. y's entry is
      `rises (rel_occupies y i) ∧ rel_occupies y c2` for a travel region c2 with `st_lane_enters c2 i`.
    r5: y's entry `onceWithin .time p.simultaneous_entry_window x` or `within` the same window ahead.
    r4: `forallRegion highway h, not (st_on_way c1 h ∧ st_on_way c2 h)`.
    r6/r9: `rel_bearing x y right` and `rel_bearing y x left` at the judged observation.
    r12: no travel region r that is i itself (`same r i`) or enters i (`st_lane_enters r i`) is
      governed (`dev_governs`) by a traffic signal, stop sign or yield sign.
    r13: dot product of the normalised `st_lane_direction` of c1 and c2 below
      `-p.opposite_direction_tolerance`; c2 is the carrier y entered through.
    r14–r16: some road user v that is x or y (`same v x ∨ same v y`) shows turn indicator left or
      arm signal left (r15), or occupies i and is `drv_motion_yawing_left` (p.yaw_rate_resolution)
      or `drv_motion_turned_left_since_entering` i (p.turn_heading_change_min,
      p.heading_since_step_carla_scene_graph) (r16); read at the judged observation. The exception
      lifts the duty as `not (opposite ∧ leftTurnOfOne)`, inside the choice of c2.
    r8: `prim_closest_approach_within x y [p.conflict_horizon]` and
      `prim_closest_approach_distance x y [p.conflict_horizon] < p.conflict_clearance`.
    Applicability: some (i, c1, y) of the whole selection. Obligation: for every (i, c1, y), the
      whole selection (window, bearings, device control and the exception included) implies no
      conflict.
  Choices the text did not dictate (none declared as narrowings: each is the record's own wording):
    - The map relations of c2 (st.lane_enters, st.on_way, st.lane_direction) are static and are read
      at the judged observation; only y's entry through c2 (occupancy rising, occupancy of c2) is
      read in the window.
    - The left-turn signal or turn of x or y (r14–r16) is read at the judged observation, x's
      entry, as the applicability's "at the judged observation ... the pair is not excepted" puts it.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_250_2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pConflictClearance : Term := .param "p.conflict_clearance"
def pConflictHorizon : Term := .param "p.conflict_horizon"
def pHeadingSinceStepCarlaSceneGraph : Term := .param "p.heading_since_step_carla_scene_graph"
def pOppositeDirectionTolerance : Term := .param "p.opposite_direction_tolerance"
def pSimultaneousEntryWindow : Term := .param "p.simultaneous_entry_window"
def pTurnHeadingChangeMin : Term := .param "p.turn_heading_change_min"
def pYawRateResolution : Term := .param "p.yaw_rate_resolution"

def zeroMetres : Term := .lit Q.zero .metre

/-- Quantified variables: the intersection `i`, x's carrier `c1`, the other vehicle `y`, y's
    carrier `c2`, a highway `h`, a controlled travel region `r`, a device `d`, and `v`, the one of
    x and y whose left turn the exception reads. -/
def vI : Arg := .var "i"
def vC1 : Arg := .var "c1"
def vC2 : Arg := .var "c2"
def vY : Arg := .var "y"
def vH : Arg := .var "h"
def vR : Arg := .var "r"
def vD : Arg := .var "d"
def vV : Arg := .var "v"

def occupies (u r : Arg) : Formula := .atom "rel_occupies" [u, r] []
def entersAt (c i : Arg) : Formula := .atom "st_lane_enters" [c, i] []
def onWay (c h : Arg) : Formula := .atom "st_on_way" [c, h] []

/-- r2, r6, r9, r14: a member of the admitted aggregate DEF-NRS-484A-320::vehicle. -/
def isVehicle (u : Arg) : Formula := .atom "ru_aggregate" [u, .lit "DEF-NRS-484A-320::vehicle"] []

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := isVehicle vX

/-- r12: a device of the kind governs travel region `r`. -/
def governedBy (kind : String) : Formula :=
  .existsDevice (.lit kind) "d" (.atom "dev_governs" [vD, vR] [])

/-- r12: intersection `i` is controlled by an official traffic-control device: a traffic signal,
    stop sign or yield sign governs `i` itself or a carrier that enters `i` (st.lane_enters). -/
def controlled : Formula :=
  .existsRegion (.lit "travel_region") "r"
    (.and (.or (.same vR vI) (entersAt vR vI))
          (.or (governedBy "traffic_signal") (.or (governedBy "stop_sign") (governedBy "yield_sign"))))

/-- One component of a carrier's designated direction (st.lane_direction, read normalised). -/
def dir (c : Arg) (k : String) : Term := .measure "st_lane_direction" [c, .lit k]

/-- r13: the designated directions of c1 and c2 have a dot product below the negative of
    p.opposite_direction_tolerance: x and y approach each other from opposite directions. -/
def oppositeDirections : Formula :=
  .cmp (.add (.mul (dir vC1 "x") (dir vC2 "x")) (.mul (dir vC1 "y") (dir vC2 "y")))
    .lt (.neg pOppositeDirectionTolerance)

/-- r14–r16: one of the two vehicles (`v` is x or y) signals a left turn (r15: turn indicator
    left or arm signal left) or is making one (r16: occupying i while yawing to the left, or having
    turned to the left since it entered i). Read at the judged observation. -/
def leftTurnOfOne : Formula :=
  .existsUser "v"
    (.and (.or (.same vV vX) (.same vV vY))
      (.or (.atom "sig_turn_indicator" [vV, .lit "left"] [])
        (.or (.atom "sig_hand_signal" [vV, .lit "left"] [])
          (.and (occupies vV vI)
            (.or (.derived "drv_motion_yawing_left" [vV] [pYawRateResolution])
                 (.derived "drv_motion_turned_left_since_entering" [vV, vI]
                    [pTurnHeadingChangeMin, pHeadingSinceStepCarlaSceneGraph]))))))

/-- r3/r5 for y: y's footprint first overlaps i while it overlaps its carrier c2. -/
def entryOfY : Formula := .and (.rises (occupies vY vI)) (occupies vY vC2)

/-- r3, r4, r5, r13–r16 for y's approach: a carrier c2 entering i, on no highway that also carries
    c1, through which y enters i within p.simultaneous_entry_window behind or ahead of x's entry;
    and the pair is not excepted (opposite directions with a left turn of one of them). The map
    relations of c2 (st.lane_enters, st.on_way, st.lane_direction) are static and read at the
    judged observation; y's entry through c2 is read in the window. -/
def otherApproach : Formula :=
  .existsRegion (.lit "travel_region") "c2"
    (.and (entersAt vC2 vI)
      (.and (.forallRegion (.lit "highway") "h" (.not (.and (onWay vC1 vH) (onWay vC2 vH))))
        (.and (.or (.onceWithin .time pSimultaneousEntryWindow "x" entryOfY)
                   (.within .time pSimultaneousEntryWindow "x" entryOfY))
              (.not (.and oppositeDirections leftTurnOfOne)))))

/-- The whole selection of (i, c1, y): x enters i at this observation (rel.occupies rising) while
    occupying c1 with st.lane_enters c1 i; i is not device-controlled (r12); y, another vehicle,
    is on x's right and x on y's left (rel.bearing lateral signs); y enters i from a different
    highway at approximately the same time, the pair not excepted. -/
def selection : Formula :=
  .and (.rises (occupies vX vI))
    (.and (occupies vX vC1)
      (.and (entersAt vC1 vI)
        (.and (.not controlled)
          (.and (.not (.same vY vX))
            (.and (isVehicle vY)
              (.and (.atom "rel_bearing" [vX, vY, .lit "right"] [])
                (.and (.atom "rel_bearing" [vY, vX, .lit "left"] [])
                  otherApproach)))))))

/-- r8: the constant-velocity conflict: the centres approach within p.conflict_horizon to a
    centre distance below p.conflict_clearance. -/
def conflict : Formula :=
  .and (.derived "prim_closest_approach_within" [vX, vY] [pConflictHorizon])
       (.cmp (.quantity "prim_closest_approach_distance" [vX, vY] [pConflictHorizon])
          .lt pConflictClearance)

/-- Applicability: r2 (trigger): When two vehicles; r3 (trigger): enter an intersection; r4 (condition): from different highways; r9 (condition): to the vehicle on the right.; r12 (exception, lifts_duty: negated): this section does not apply at intersections controlled by official traffic-control devices; r13 (exception, lifts_duty: negated): or to vehicles approaching each other from opposite directions,; r14 (exception, lifts_duty: negated): when the driver of one of the vehicles; r15 (exception, lifts_duty: negated): is intending to; r16 (exception, lifts_duty: negated): or is making a left turn. -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i"
    (.existsRegion (.lit "travel_region") "c1" (.existsUser "y" selection))

/-- Obligation: r5 (standard): at approximately the same time,; r7 (obligation): shall yield; r8 (standard): the right-of-way.
    For every (i, c1, y) of the whole selection, x's entry is made without the predicted conflict. -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.forallRegion (.lit "travel_region") "c1"
      (.forallUser "y" (.implies selection (.not conflict))))

def rule : Rule :=
  { id := "NRS_484B_250_2"
    laws := ["NRS-484B-250-2"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "'at approximately the same time': the two entries into the intersection are close enough in time that neither vehicle could have cleared the conflict before the other arrived"
          concepts := ["kin.time", "rel.occupies", "st.intersection", "st.lane_enters"]
          params := ["p.simultaneous_entry_window"]
          convention := "entry-time tolerance: y's entry into i (its footprint first overlapping i while overlapping its approach carrier c2) occurs at some observation within p.simultaneous_entry_window of time behind (onceWithin) or ahead of (within) x's entry, the judged observation; the window is about one follow-up headway at an unsignalized intersection."
          surrogate := false }
      , { standard := "right-of-way (DEF-NRS-484A-210): a vehicle 'approaching under such circumstances of direction, speed and proximity as to give rise to the danger of a crash unless one grants precedence to the other'"
          concepts := ["prim.closest_approach_distance", "prim.closest_approach_within"]
          params := ["p.conflict_horizon", "p.conflict_clearance"]
          convention := "constant-velocity closest-approach conflict check: the centres of x and y approach within p.conflict_horizon with a centre distance at closest approach below p.conflict_clearance; direction and speed through the extrapolated velocities, proximity through the present positions."
          surrogate := false } ]
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_250_2
