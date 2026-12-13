/-
  NRS_484B_257_1_o1 — NRS-484B-257-1

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    e1 (exception): Except when traffic is being controlled by a police officer
    e2 (exception): or a traffic-control signal:
    e3 (boilerplate): 1.
    e4 (trigger): When proper signs have been erected,
    e5 (subject): the driver of a vehicle
    e6 (obligation): shall stop or yield at a clearly marked stop line or, if there is none, before entering the crosswalk on the near side of the intersection or, if there is none, then at the point nearest the intersection where the driver has a view of approaching traffic on the through highway.
    e10 (sibling): After having stopped or, in the event of a yield sign, slowed or stopped, the driver shall yield the right-of-way to other vehicles which have entered the intersection from such through highway or which are approaching so closely on such through highway as to constitute an immediate hazard during the time such driver is moving across or within the intersection.

  Elements (span → atoms, derived):
    e1: atoms ['dev.human_direction', 'dev.governs', 'ru.aggregate=DEF-NRS-484A-285::traffic', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived []
    e2: atoms ['dev.traffic_signal', 'dev.governs', 'dev.inoperative'], derived []
    e4: atoms ['dev.stop_sign', 'dev.yield_sign', 'dev.governs', 'st.lane_enters', 'st.travel_region', 'rel.occupies', 'st.intersection'], derived []
    e5: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    e6: atoms ['dev.stop_sign', 'dev.yield_sign', 'kin.accel_longitudinal', 'st.stop_line', 'st.entrance_of', 'st.region_geometry', 'prim.region_offset_along', 'st.travel_region', 'st.crosswalk', 'rel.occupies', 'st.intersection', 'st.sight_along_way', 'st.highway', 'st.on_way'], derived ['drv.motion.halted']

  How each span is written.
    e5: the class of x is `ru_aggregate x "DEF-NRS-484A-320::vehicle"`.
    e4 (trigger) with the event: some intersection i (st.intersection) that x enters at the judged
      observation (`rises (rel_occupies x i)`), and some carrier c (st.travel_region) that x occupies
      there or at the observation before (`rel_occupies x c ∨ rises ¬rel_occupies x c`), with
      `st_lane_enters c i`, governed (dev_governs) by a dev.stop_sign or a dev.yield_sign. The
      travel regions include the intersection itself, which is no approach to itself; `c` is
      written as another region than `i` (`¬ same c i`), since a source records no entrance for an
      intersection and `st_lane_enters i i` would otherwise stay unobserved (no condition the
      record does not state: an intersection is not a carrier `st_lane_enters` admits).
    e1 (lifts_duty): x is traffic (`ru_aggregate x "DEF-NRS-484A-285::traffic"`) and some
      dev.human_direction of role police_officer governs c or i.
    e2 (lifts_duty): some dev.traffic_signal governs c or i and is in operation: dev_inoperative
      false and not showing `dark`.
      Both exceptions speak of the selected carrier and intersection, so they are part of the
      selection (rule 3c): the applicability negates them per (c, i), and the obligation repeats the
      whole selection, exceptions included, for every (c, i) it quantifies over.
    e6: for every selected (c, i) the act is searched back from the entry with `since`:
      act = (x at rest (drv.motion.halted, p.speed_resolution) at the place)
          ∨ (no stop sign governs c ∧ kin.accel_longitudinal < −p.decel_resolution ∧ x not past the place).
      The place, in the words' order, through c (`byMark`):
        (1) a stop line marked_by pavement with st_entrance_of m c: body within
            p.stop_point_tolerance (st_region_geometry_distance) and prim_region_offset_along x m c ≥ 0;
        (2) only where every pavement-marked stop line's list excludes c: a crosswalk with
            st_entrance_of w c, footprint overlapping neither w nor i, offset along c > 0, body within
            the tolerance;
        (3) only where moreover every crosswalk's list excludes c: x on c, not overlapping i, body
            within the tolerance of i, and st_sight_along_way ≥ p.stop_view_sight_distance along every
            highway h with st_on_way i h and not st_on_way c h.
      "Not past the place" is, per mark, offset ≥ 0 (line), offset > 0 (crosswalk), on c and
      outside i (place 3).
      History bound: the search stops at the approach start, the observation at which x, on c, is
      short of the governing mark along c (offset > 0) and farther than the tolerance from it (for
      place (3), farther than the tolerance from i), and at x's previous entry into i, read through
      the exit from i that must lie between a previous entry and this one
      (`rises ¬rel_occupies x i`). Nothing else ends it; the recording's start is not a boundary but
      `since` reads only what the recording holds.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_257_1_o1

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pDecelResolution : Term := .param "p.decel_resolution"
def pSpeedResolution : Term := .param "p.speed_resolution"
def pStopPointTolerance : Term := .param "p.stop_point_tolerance"
def pStopViewSightDistance : Term := .param "p.stop_view_sight_distance"

def zeroMetres : Term := .lit Q.zero .metre

/-! Leaves. -/

def occ (r : String) : Formula := .atom "rel_occupies" [vX, .var r] []
def governs (d r : String) : Formula := .atom "dev_governs" [.var d, .var r] []
def entranceOf (mk c : String) : Formula := .atom "st_entrance_of" [.var mk, .var c] []
def dist (r : String) : Term := .measure "st_region_geometry_distance" [vX, .var r]
def offAlong (r c : String) : Term := .quantity "prim_region_offset_along" [vX, .var r, .var c] []
def halted : Formula := .derived "drv_motion_halted" [vX] [pSpeedResolution]
def slowing : Formula := .cmp (.measure "kin_accel_longitudinal" [vX]) .lt (.neg pDecelResolution)
def within (r : String) : Formula := .cmp (dist r) .le pStopPointTolerance
def beyond (r : String) : Formula := .cmp (dist r) .gt pStopPointTolerance

def and3 (a b c : Formula) : Formula := .and a (.and b c)
def and4 (a b c d : Formula) : Formula := .and a (.and b (.and c d))

/-! The governing devices and the exceptions, per carrier `c` and intersection `i`. -/

/-- A stop sign governs c. -/
def stopGoverns (c : String) : Formula :=
  .existsDevice (.lit "stop_sign") "ds" (governs "ds" c)

/-- e4: a stop sign or a yield sign governs c. -/
def signGoverns (c : String) : Formula :=
  .or (stopGoverns c) (.existsDevice (.lit "yield_sign") "dy" (governs "dy" c))

/-- e1: x's traffic controlled by a police officer governing c or i. -/
def policeControls (c i : String) : Formula :=
  .and (.atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-285::traffic"] [])
    (.existsDevice (.lit "human_direction") "dp"
      (.and (.atom "dev_human_direction_role" [.var "dp", .lit "police_officer"] [])
            (.or (governs "dp" c) (governs "dp" i))))

/-- e2: a traffic-control signal in operation governing c or i. -/
def signalControls (c i : String) : Formula :=
  .existsDevice (.lit "traffic_signal") "dt"
    (and3 (.or (governs "dt" c) (governs "dt" i))
          (.not (.atom "dev_inoperative" [.var "dt"] []))
          (.not (.atom "dev_traffic_signal_shows" [.var "dt", .lit "dark"] [])))

/-- The entry: x enters i here. -/
def entry (i : String) : Formula := .rises (occ i)

/-- The selection of carrier c for intersection i at the entry (e4 with e1, e2 negated). The
    intersection itself is a travel region but no approach to itself: `c` is another region than
    `i` (the source records no entrance for an intersection, so `st_lane_enters i i` is unobserved,
    never false, and would otherwise leave every verdict open on it). -/
def selected (c i : String) : Formula :=
  .and (.not (.same (.var c) (.var i)))
  <| .and (.or (occ c) (.rises (.not (occ c))))
    (.and (.atom "st_lane_enters" [.var c, .var i] [])
      (and3 (signGoverns c) (.not (policeControls c i)) (.not (signalControls c i))))

/-! The place (e6), in the words' order. -/

/-- No pavement-marked stop line's (observed) entrance list includes c. -/
def noLine (c : String) : Formula :=
  .forallRegion (.lit "stop_line") "mn"
    (.implies (.atom "st_stop_line_marked_by" [.var "mn", .lit "pavement"] [])
              (.not (entranceOf "mn" c)))

/-- No crosswalk's (observed) entrance list includes c. -/
def noCrosswalk (c : String) : Formula :=
  .forallRegion (.lit "crosswalk") "wn" (.not (entranceOf "wn" c))

/-- A formula stated per governing mark of c: `f1 m` at a pavement-marked stop line m marking c;
    where there is none, `f2 w` at a crosswalk w marking c; where there is neither, `f3`. -/
def byMark (c : String) (f1 f2 : String → Formula) (f3 : Formula) : Formula :=
  .or (.existsRegion (.lit "stop_line") "m"
        (and3 (.atom "st_stop_line_marked_by" [.var "m", .lit "pavement"] []) (entranceOf "m" c) (f1 "m")))
      (.and (noLine c)
        (.or (.existsRegion (.lit "crosswalk") "w" (.and (entranceOf "w" c) (f2 "w")))
             (.and (noCrosswalk c) f3)))

/-- Place (3)'s view: sight along every through highway of i (one c does not lie on). -/
def viewOfThrough (c i : String) : Formula :=
  .forallRegion (.lit "highway") "h"
    (.implies (.and (.atom "st_on_way" [.var i, .var "h"] []) (.not (.atom "st_on_way" [.var c, .var "h"] [])))
              (.cmp (.measure "st_sight_along_way" [vX, .var "h"]) .ge pStopViewSightDistance))

/-- x at rest at the place. -/
def restAtPlace (c i : String) : Formula :=
  .and halted
    (byMark c
      (fun mk => .and (within mk) (.cmp (offAlong mk c) .ge zeroMetres))
      (fun w => and4 (.not (occ w)) (.not (occ i)) (.cmp (offAlong w c) .gt zeroMetres) (within w))
      (and4 (occ c) (.not (occ i)) (within i) (viewOfThrough c i)))

/-- Under a yield sign only: x slowing, not past the place. -/
def slowingShort (c i : String) : Formula :=
  and3 (.not (stopGoverns c)) slowing
    (byMark c
      (fun mk => .cmp (offAlong mk c) .ge zeroMetres)
      (fun w => .cmp (offAlong w c) .gt zeroMetres)
      (.and (occ c) (.not (occ i))))

/-- The approach start: x on c, short of the governing mark and farther than the tolerance from it
    (for place (3), farther than the tolerance from i). -/
def approachStart (c i : String) : Formula :=
  .and (occ c)
    (byMark c
      (fun mk => .and (.cmp (offAlong mk c) .gt zeroMetres) (beyond mk))
      (fun w => .and (.cmp (offAlong w c) .gt zeroMetres) (beyond w))
      (beyond i))

/-- The act found since the approach start and since x last left i. -/
def actSince (c i : String) : Formula :=
  .since (.and (.not (approachStart c i)) (.not (.rises (.not (occ i)))))
         (.or (restAtPlace c i) (slowingShort c i))

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- Applicability: e1 (exception, lifts_duty: negated): Except when traffic is being controlled by a police officer; e2 (exception, lifts_duty: negated): or a traffic-control signal:; e4 (trigger): When proper signs have been erected, -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i"
    (.and (entry "i") (.existsRegion (.lit "travel_region") "c" (selected "c" "i")))

/-- Obligation: e6 (obligation): shall stop or yield at a clearly marked stop line or, if there is none, before entering the crosswalk on the near side of the intersection or, if there is none, then at the point nearest the intersection where the driver has a view of approaching traffic on the through highway. -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.forallRegion (.lit "travel_region") "c"
      (.implies (.and (entry "i") (selected "c" "i")) (actSince "c" "i")))

def rule : Rule :=
  { id := "NRS_484B_257_1_o1"
    laws := ["NRS-484B-257-1"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    purposes := [.deviceInstruction]
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_257_1_o1
