/-
  NRS_484A_450_2 — NRS-484A-450-2

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    a0 (boilerplate): 2.
    a1 (subject): Every driver of a vehicle
    a2 (trigger): approaching a stop intersection
    a3 (trigger): indicated by a stop sign
    a4 (obligation): shall stop before entering the crosswalk on the near side of the intersection or, if there is no crosswalk, shall stop at a clearly marked stop line, or if none, then at the point nearest the intersecting highway
    a5 (standard): where the driver has a view of approaching traffic on the intersecting highway
    a6 (trigger): before entering the intersection

  Elements (span → atoms, derived):
    a1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    a2: atoms ['st.intersection', 'st.lane_enters', 'rel.occupies', 'st.lane', 'st.roadway', 'st.travel_region'], derived []
    a3: atoms ['dev.stop_sign', 'dev.governs'], derived []
    a4: atoms ['st.crosswalk', 'st.stop_line', 'st.entrance_of', 'st.region_geometry', 'prim.region_offset_along', 'rel.occupies', 'st.highway', 'st.on_way', 'st.intersection'], derived ['drv.motion.halted']
    a6: atoms ['st.intersection', 'rel.occupies'], derived []

  How each is written.
    a1: `ru_aggregate x "DEF-NRS-484A-320::vehicle"` is x's class (the driver read through the
        vehicle's controlled motion, the record's agency reading).
    a6: the entry into intersection i is `rises (rel_occupies x i)`: x's footprint overlaps i here
        and did not at the observation before.
    a2: the approach carrier c is a region of the abstract kind travel_region that is a lane or a
        roadway (`st_lane c ∨ st_roadway c`), whose entrance end is i (`st_lane_enters c i`), and
        that x occupied at the observation before the entry. "At the observation before" is
        written `atPrev φ := since (occupies x i) (¬ occupies x i ∧ φ)`: at an entry instant (x in
        i now, not at the observation before) it is exactly φ at the observation before.
    a3: a stop sign d governs c, or governs i itself (`dev_governs d c ∨ dev_governs d i`).
        The applicability is some intersection i and some such carrier c; the obligation
        re-selects them with the same formula (`selection`) and binds the duty through every such
        carrier (met through every one, violated through any).
    a4: the place on c, in the law's order, each with its search:
        (1) a crosswalk k with `st_entrance_of k c`: a halt (`drv_motion_halted`, p.speed_resolution)
            with x not occupying k, `prim_region_offset_along x k c ≥ 0` and
            `st_region_geometry_distance x k ≤ p.stop_point_tolerance`;
        (2) where no crosswalk marks c: a stop line l marked_by pavement with `st_entrance_of l c`:
            a halt with the body within the tolerance of l, l not behind x (offset ≥ 0, or x on
            l), and x not occupying i;
        (3) where no pavement stop line marks c either: a highway h on which i lies and c does
            not (`st_on_way`): a halt with x not occupying i, its body within the tolerance of h,
            and (a5) `st_sight_along_way x h ≥ p.stop_view_sight_distance`.
        The governing place is chosen by implications, so an unobserved association leaves the
        duty unknown only where the candidate places disagree.
        Search: `search halt start` is, at the observation before the entry, `since (¬start ∧
        ¬entry) halt` (the halt found with no approach start and no earlier entry into i after
        it), or else false where an approach start or an earlier entry was reached
        (`since tt (start ∨ entry)`), and unknown (`definedWhen … ff`) where the recording reaches
        neither. The approach start of places 1 and 2: x, on a carrier the mark is recorded as
        marking (`∃ c2. occupies x c2 ∧ st_entrance_of m c2`), outside the mark's zone upstream
        (not occupying it, offset along c > 0, distance > tolerance), for every mark of the
        place's kind that marks c; of place 3: x on c, outside the zone of every intersecting
        highway upstream.
    a5: the record's operationalization, `st_sight_along_way` against p.stop_view_sight_distance,
        read at the halt of place 3.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484A_450_2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pSpeedResolution : Term := .param "p.speed_resolution"
def pStopPointTolerance : Term := .param "p.stop_point_tolerance"
def pStopViewSightDistance : Term := .param "p.stop_view_sight_distance"

def zeroMetres : Term := .lit Q.zero .metre

/-- A quantifier variable as an argument. -/
def v (n : String) : Arg := .var n

/-- x's footprint overlaps region `r`. -/
def occ (r : String) : Formula := .atom "rel_occupies" [vX, v r] []

/-- a6: x enters the intersection i here. -/
def entry : Formula := .rises (occ "i")

/-- φ at the observation before the entry into i (exact at an entry instant). -/
def atPrev (φ : Formula) : Formula := .since (occ "i") (.and (.not (occ "i")) φ)

/-- a2: c is a lane, or a roadway recorded as a directed approach segment. -/
def carrierKind : Formula := .or (.atom "st_lane" [v "c"] []) (.atom "st_roadway" [v "c"] [])

/-- a2: c's entrance end is i. -/
def entersI : Formula := .atom "st_lane_enters" [v "c", v "i"] []

/-- a3: a stop sign governs c, or governs i itself. -/
def stopSignGoverns : Formula :=
  .existsDevice (.lit "stop_sign") "d"
    (.or (.atom "dev_governs" [v "d", v "c"] []) (.atom "dev_governs" [v "d", v "i"] []))

/-- The selection of i and c: x enters i here, and at the observation before occupied c, a lane
    or roadway entering i that a stop sign governs (or i is governed by one). -/
def selection : Formula :=
  .and entry (.and carrierKind (.and entersI (.and (atPrev (occ "c")) stopSignGoverns)))

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- Applicability: a2 (trigger): approaching a stop intersection; a3 (trigger): indicated by a stop sign; a6 (trigger): before entering the intersection -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i" (.existsRegion (.lit "travel_region") "c" selection)

/-- a4: x at rest. -/
def halted : Formula := .derived "drv_motion_halted" [vX] [pSpeedResolution]

/-- Ground distance from x's body to region `r`. -/
def dist (r : String) : Term := .measure "st_region_geometry_distance" [vX, v r]

/-- Signed offset from x's reference point to region `r` along c's designated direction. -/
def offsetAlong (r : String) : Term := .quantity "prim_region_offset_along" [vX, v r, v "c"] []

def withinReach (r : String) : Formula := .cmp (dist r) .le pStopPointTolerance
def notBehind (r : String) : Formula := .cmp (offsetAlong r) .ge zeroMetres

/-- x outside the stopping zone of `r`, upstream along c. -/
def upstreamOf (r : String) : Formula :=
  .and (.not (occ r))
    (.and (.cmp (offsetAlong r) .gt zeroMetres) (.cmp (dist r) .gt pStopPointTolerance))

/-- x on a carrier that mark `m` is recorded as marking. -/
def onCarrierMarkedBy (m : String) : Formula :=
  .existsRegion (.lit "travel_region") "c2"
    (.and (occ "c2") (.atom "st_entrance_of" [v m, v "c2"] []))

/-- The search back from the entry: the halt found before the approach start or an earlier entry
    (compliant); false where it reaches either without the halt; unknown where it reaches neither. -/
def search (halt start : Formula) : Formula :=
  .or (atPrev (.since (.and (.not start) (.not entry)) halt))
      (.definedWhen (atPrev (.since .tt (.or start entry))) .ff)

-- Place (1): the near-side crosswalk.
def cwMarks : Formula := .atom "st_entrance_of" [v "k", v "c"] []
def crosswalkGoverns : Formula := .existsRegion (.lit "crosswalk") "k" cwMarks
def haltAtCrosswalk : Formula :=
  .existsRegion (.lit "crosswalk") "k"
    (.and cwMarks (.and halted (.and (.not (occ "k")) (.and (notBehind "k") (withinReach "k")))))
def startCrosswalk : Formula :=
  .forallRegion (.lit "crosswalk") "k"
    (.implies cwMarks (.and (onCarrierMarkedBy "k") (upstreamOf "k")))

-- Place (2): a clearly marked stop line.
def slMarks : Formula :=
  .and (.atom "st_entrance_of" [v "l", v "c"] [])
       (.atom "st_stop_line_marked_by" [v "l", .lit "pavement"] [])
def stopLineGoverns : Formula := .existsRegion (.lit "stop_line") "l" slMarks
def haltAtStopLine : Formula :=
  .existsRegion (.lit "stop_line") "l"
    (.and slMarks (.and halted (.and (withinReach "l")
      (.and (.or (notBehind "l") (occ "l")) (.not (occ "i"))))))
def startStopLine : Formula :=
  .forallRegion (.lit "stop_line") "l"
    (.implies slMarks (.and (onCarrierMarkedBy "l") (upstreamOf "l")))

-- Place (3): the point nearest the intersecting highway, with the view of a5.
def intersectingWay : Formula :=
  .and (.atom "st_on_way" [v "i", v "h"] []) (.not (.atom "st_on_way" [v "c", v "h"] []))
def haltNearWay : Formula :=
  .existsRegion (.lit "highway") "h"
    (.and intersectingWay (.and halted (.and (.not (occ "i")) (.and (withinReach "h")
      (.cmp (.measure "st_sight_along_way" [vX, v "h"]) .ge pStopViewSightDistance)))))
def startWay : Formula :=
  .forallRegion (.lit "highway") "h"
    (.implies intersectingWay (.and (occ "c") (upstreamOf "h")))

/-- The duty through one carrier c into i: the governing place, in the law's order. -/
def duty : Formula :=
  .and (.implies crosswalkGoverns (search haltAtCrosswalk startCrosswalk))
       (.implies (.not crosswalkGoverns)
          (.and (.implies stopLineGoverns (search haltAtStopLine startStopLine))
                (.implies (.not stopLineGoverns) (search haltNearWay startWay))))

/-- Obligation: a4 (obligation): shall stop before entering the crosswalk on the near side of the intersection or, if there is no crosswalk, shall stop at a clearly marked stop line, or if none, then at the point nearest the intersecting highway; a5 (standard): where the driver has a view of approaching traffic on the intersecting highway -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.forallRegion (.lit "travel_region") "c" (.implies selection duty))

def rule : Rule :=
  { id := "NRS_484A_450_2"
    laws := ["NRS-484A-450-2"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    purposes := [.deviceInstruction]
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "the driver has a view of approaching traffic on the intersecting highway"
          concepts := ["st.sight_along_way"]
          params := ["p.stop_view_sight_distance"]
          convention := "intersection sight distance for departure from a stop-controlled approach: at the halt, the sight along the intersecting highway (st.sight_along_way, 'the distance along a way ... in each direction from the point of that way nearest a road user ... within which another vehicle on that way ... could be seen from the road user's eye ...; the smaller of the two directions') is at least p.stop_view_sight_distance"
          surrogate := false } ]
    residues := []
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484A_450_2
