/-
  NRS_484B_250_4_o2 — NRS-484B-250-4

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (boilerplate): 4.
    s2 (trigger): When a vehicle enters an intersection
    s3 (condition): controlled by a traffic-control signal which is installed and has its vehicular signals uncovered, but is inoperative
    s4 (condition): at the time the vehicle enters the intersection
    s5 (subject): the driver of the vehicle
    s6 (sibling): shall proceed as if a stop sign had been erected at each entrance to the intersection and shall stop
    s7 (sibling): at a clearly marked stop line
    s8 (sibling): or, if there is none, before entering the crosswalk on the near side of the intersection
    s9 (sibling): or, if there is none, at the point nearest the intersection where the driver has a view of approaching traffic on the through highway.
    s10 (condition): After making such a stop,
    s11 (subject): the driver
    s12 (standard): shall proceed cautiously, yielding
    s13 (obligation): to vehicles which have previously completed a stop or are within the intersection.

  Elements (span → atoms, derived):
    s2: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.occupies', 'st.intersection', 'st.lane_enters', 'st.travel_region'], derived []
    s3: atoms ['dev.traffic_signal', 'dev.governs', 'dev.inoperative', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived []
    s4: atoms ['rel.occupies', 'st.intersection'], derived []
    s5: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s10: atoms ['st.stop_line', 'st.crosswalk', 'st.entrance_of', 'st.region_geometry', 'prim.region_offset_along', 'st.sight_along_way', 'st.on_way', 'st.highway', 'rel.occupies', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived ['drv.motion.halted']
    s11: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s13: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.occupies', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived ['drv.motion.halted']

  How each span is written.
    s5/s11 (subject, agency): the binder `x`, class `ru_aggregate x DEF-NRS-484A-320::vehicle`.
    s2/s4 (entry): an intersection `i` and a carrier `c` (quantifier kind `travel_region`, as
      named) with `st_lane_enters c i`; the entry `t` is an observation at which
      `rises (rel_occupies x i)`. The applicability holds at every observation `u` with
      `since (rel_occupies x i) (entry at t)`: x has occupied `i` at every observation after `t`.
    s3 (inoperative signal, read at t): some `traffic_signal` device `d` with
      `dev_governs d c ∨ dev_governs d i` and `dev_inoperative d` (the atom's contract carries
      "installed", "uncovered" and "showing no valid indication").
    s10 (after such a stop, the search through c, run back from t): at `t`,
      `since (occupies x c ∨ occupies x i) (halted x ∧ place)`: x was at rest
      (`drv_motion_halted`, p.speed_resolution) at an observation at which it stood at the place,
      and at every later observation up to t it occupied `c` (or, at t itself, `i`): it occupied
      `c` at t or at the observation before. The place, in the words' order:
        (s7) a stop line `sl` marking c (`st_entrance_of sl c`) marked on the pavement
             (`st_stop_line_marked_by sl pavement`), x's body within p.stop_point_tolerance of it
             (`st_region_geometry_distance`), and x's reference point not past it along c's
             direction (`prim_region_offset_along x sl c ≥ 0`);
        (s8) where no pavement-marked stop line marks c: a crosswalk `cw` marking c, x not
             occupying it (not entered) and within p.stop_point_tolerance of it;
        (s9) where neither: x outside `i`, within p.stop_point_tolerance of `i`, and for every
             highway `w` that `i` lies on and `c` does not (the intersecting highway:
             `st_on_way i w ∧ ¬ st_on_way c w`), `st_sight_along_way x w ≥
             p.stop_view_sight_distance`.
    s12/s13 (obligation), the selection of `i` and `c` restated whole as the antecedent:
      (A, cautiously, at u) x at rest, or no road user y other than x in predicted conflict with
          x (`prim_closest_approach_within x y h` and `prim_closest_approach_distance x y h <
          p.conflict_clearance`);
      (B, at the entry t, read through `since (occupies x i) (rises (occupies x i) ∧ …)`, whose
          only witness in the current run is t)
          (B1) no vehicle y other than x occupying `i` in that predicted conflict with x;
          (B2) no vehicle y other than x on a carrier `cy` with `st_lane_enters cy i` that x does
               not occupy, having occupied `cy` and not `i` at every observation since a rise of
               `drv_motion_halted y`, with `sinceRise (halted y) > sinceRise (halted x)`.

  Choices the record left open:
    - s12 (narrowing, reading): the operationalization's convention reads cautious proceeding as
      "x not moving within i while it is in such a conflict"; (A) is therefore excused where x is
      at rest (`drv_motion_halted x`). Without it, (A) at t would contain (B1) whole.
    - s10: "at a clearly marked stop line" is read with the claimed offset as the reference point
      not past the line; "each intersecting highway" as every highway `i` lies on and `c` does not.
      These are how the record's claimed atoms are joined, not narrowings of the condition.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_250_4_o2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pConflictClearance : Term := .param "p.conflict_clearance"
def pConflictHorizon : Term := .param "p.conflict_horizon"
def pSpeedResolution : Term := .param "p.speed_resolution"
def pStopPointTolerance : Term := .param "p.stop_point_tolerance"
def pStopViewSightDistance : Term := .param "p.stop_view_sight_distance"

def zeroMetres : Term := .lit Q.zero .metre

def vehicleId : String := "DEF-NRS-484A-320::vehicle"

/-- Road user `a` is a vehicle (the admitted aggregate). -/
def vehicle (a : String) : Formula := .atom "ru_aggregate" [.var a, .lit vehicleId] []

/-- Road user `a`'s footprint overlaps region `r`. -/
def occ (a r : String) : Formula := .atom "rel_occupies" [.var a, .var r] []

/-- Road user `a` at rest. -/
def halted (a : String) : Formula := .derived "drv_motion_halted" [.var a] [pSpeedResolution]

/-- Carrier `c` is an approach to intersection `i`. -/
def laneEnters (c i : String) : Formula := .atom "st_lane_enters" [.var c, .var i] []

/-- Line or crosswalk `l` marks carrier `c`'s entrance. -/
def entranceOf (l c : String) : Formula := .atom "st_entrance_of" [.var l, .var c] []

/-- Stop line `l` is marked on the pavement. -/
def pavementLine (l : String) : Formula := .atom "st_stop_line_marked_by" [.var l, .lit "pavement"] []

/-- Ground distance from road user `a`'s body to region `r`. -/
def distTo (a r : String) : Term := .measure "st_region_geometry_distance" [.var a, .var r]

/-- Signed distance from `a`'s reference point to region `r` along carrier `l`'s direction. -/
def offsetAlong (a r l : String) : Term := .quantity "prim_region_offset_along" [.var a, .var r, .var l] []

/-- Region `r` lies on highway `w`. -/
def onWay (r w : String) : Formula := .atom "st_on_way" [.var r, .var w] []

/-- Predicted conflict of `a` and `b` (the s12 operationalization). -/
def conflict (a b : String) : Formula :=
  .and (.derived "prim_closest_approach_within" [.var a, .var b] [pConflictHorizon])
    (.cmp (.quantity "prim_closest_approach_distance" [.var a, .var b] [pConflictHorizon]) .lt pConflictClearance)

/-- s3: some traffic signal head governing `c` or `i` is inoperative. -/
def signalInoperative (c i : String) : Formula :=
  .existsDevice (.lit "traffic_signal") "d"
    (.and (.or (.atom "dev_governs" [.var "d", .var c] []) (.atom "dev_governs" [.var "d", .var i] []))
      (.atom "dev_inoperative" [.var "d"] []))

/-- s7: x at a pavement-marked stop line marking `c`. -/
def atStopLine (c : String) : Formula :=
  .existsRegion (.lit "stop_line") "sl"
    (.and (.and (entranceOf "sl" c) (pavementLine "sl"))
      (.and (.cmp (distTo "x" "sl") .le pStopPointTolerance)
        (.cmp (offsetAlong "x" "sl" c) .ge zeroMetres)))

/-- "if there is none": no pavement-marked stop line marks `c`. -/
def noStopLine (c : String) : Formula :=
  .not (.existsRegion (.lit "stop_line") "sl" (.and (entranceOf "sl" c) (pavementLine "sl")))

/-- s8: x before (not in) the near crosswalk marking `c`, within the tolerance of it. -/
def atCrosswalk (c : String) : Formula :=
  .existsRegion (.lit "crosswalk") "cw"
    (.and (entranceOf "cw" c)
      (.and (.not (occ "x" "cw")) (.cmp (distTo "x" "cw") .le pStopPointTolerance)))

/-- "if there is none": no crosswalk marks `c`. -/
def noCrosswalk (c : String) : Formula :=
  .not (.existsRegion (.lit "crosswalk") "cw" (entranceOf "cw" c))

/-- s9: x outside `i`, within the tolerance of it, with the view along every intersecting highway. -/
def atViewPoint (c i : String) : Formula :=
  .and (.not (occ "x" i))
    (.and (.cmp (distTo "x" i) .le pStopPointTolerance)
      (.forallRegion (.lit "highway") "w"
        (.implies (.and (onWay i "w") (.not (onWay c "w")))
          (.cmp (.measure "st_sight_along_way" [vX, .var "w"]) .ge pStopViewSightDistance))))

/-- The place of "such a stop", in the words' order. -/
def stopPlace (c i : String) : Formula :=
  .or (atStopLine c)
    (.or (.and (noStopLine c) (atCrosswalk c))
      (.and (noStopLine c) (.and (noCrosswalk c) (atViewPoint c i))))

/-- s10: the search run back from the entry through `c`. -/
def suchStop (c i : String) : Formula :=
  .since (.or (occ "x" c) (occ "x" i)) (.and (halted "x") (stopPlace c i))

/-- s2/s3/s4/s10 at the entry observation t. -/
def entry (i c : String) : Formula :=
  .and (.rises (occ "x" i))
    (.and (laneEnters c i) (.and (signalInoperative c i) (suchStop c i)))

/-- x has occupied `i` continuously since such an entry. -/
def selection (i c : String) : Formula := .since (occ "x" i) (entry i c)

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := vehicle "x"

/-- Applicability: s2 (trigger): When a vehicle enters an intersection; s3 (condition): controlled by a traffic-control signal which is installed and has its vehicular signals uncovered, but is inoperative; s4 (condition): at the time the vehicle enters the intersection; s10 (condition): After making such a stop, -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i" (.existsRegion (.lit "travel_region") "c" (selection "i" "c"))

/-- (A) cautiously: x at rest, or in predicted conflict with no other road user. -/
def cautious : Formula :=
  .or (halted "x")
    (.forallUser "y" (.implies (.not (.same vX (.var "y"))) (.not (conflict "x" "y"))))

/-- (B1) no vehicle within `i` in predicted conflict with x. -/
def yieldWithin (i : String) : Formula :=
  .forallUser "y" (.implies (.not (.same vX (.var "y")))
    (.not (.and (vehicle "y") (.and (occ "y" i) (conflict "x" "y")))))

/-- (B2) no vehicle that completed its stop on another approach before x's rest and is still there. -/
def yieldStoppedFirst (i : String) : Formula :=
  .forallUser "y" (.implies (.not (.same vX (.var "y")))
    (.not (.and (vehicle "y")
      (.existsRegion (.lit "travel_region") "cy"
        (.and (laneEnters "cy" i)
          (.and (.not (occ "x" "cy"))
            (.and (.since (.and (occ "y" "cy") (.not (occ "y" i))) (.rises (halted "y")))
              (.cmp (.sinceRise (halted "y")) .gt (.sinceRise (halted "x"))))))))))

/-- Obligation: s12 (standard): shall proceed cautiously, yielding; s13 (obligation): to vehicles which have previously completed a stop or are within the intersection. -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i" (.forallRegion (.lit "travel_region") "c"
    (.implies (selection "i" "c")
      (.and cautious
        (.since (occ "x" "i") (.and (.rises (occ "x" "i")) (.and (yieldWithin "i") (yieldStoppedFirst "i")))))))

def rule : Rule :=
  { id := "NRS_484B_250_4_o2"
    laws := ["NRS-484B-250-4"]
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
          convention := "Time-to-collision conflict convention: a road user whose constant-velocity closest approach to x falls within the horizon at a centre distance below the clearance is in conflict with x. Cautious proceeding is read as x not moving within i while it is in such a conflict with any road user; yielding to a vehicle within the intersection is read as not entering i while that vehicle is in such a conflict with x; yielding to a vehicle that completed its stop earlier is precedence, read in s13 without a conflict test because a vehicle at rest shows no path."
          surrogate := false } ]
    residues := []
    narrowings :=
      [ { span := "s12"
          why := "Cautious proceeding is read, as the operationalization's convention states, as x not moving within the intersection while in predicted conflict: the conflict test of (A) is excused at an observation where x is at rest (drv.motion.halted)."
          kind := "reading" } ]
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_250_4_o2
