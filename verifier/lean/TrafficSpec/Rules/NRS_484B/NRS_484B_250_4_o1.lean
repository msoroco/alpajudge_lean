/-
  NRS_484B_250_4_o1 — NRS-484B-250-4

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (boilerplate): 4.
    s2 (trigger): When a vehicle enters an intersection
    s3 (condition): controlled by a traffic-control signal which is installed and has its vehicular signals uncovered, but is inoperative
    s4 (condition): at the time the vehicle enters the intersection
    s5 (subject): the driver of the vehicle
    s6 (obligation): shall proceed as if a stop sign had been erected at each entrance to the intersection and shall stop at a clearly marked stop line or, if there is none, before entering the crosswalk on the near side of the intersection or, if there is none, at the point nearest the intersection where the driver has a view of approaching traffic on the through highway.
    s10 (sibling): After making such a stop, the driver shall proceed cautiously, yielding to vehicles which have previously completed a stop or are within the intersection.

  Elements (span → atoms, derived):
    s2: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.occupies', 'st.intersection', 'st.lane_enters', 'st.travel_region'], derived []
    s3: atoms ['dev.traffic_signal', 'dev.governs', 'dev.inoperative', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived []
    s4: atoms ['rel.occupies', 'st.intersection'], derived []
    s5: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s6: atoms ['rel.occupies', 'st.lane_enters', 'st.travel_region', 'st.intersection', 'st.stop_line', 'st.entrance_of', 'st.region_geometry', 'prim.region_offset_along', 'st.crosswalk', 'st.sight_along_way', 'st.highway', 'st.on_way'], derived ['drv.motion.halted']

  How each span is written.
    s5  `clsX`: ru_aggregate x "DEF-NRS-484A-320::vehicle"; the driver is read through the vehicle's
        motion (the record's observable reading).
    s2/s4  `entersI`: rises (rel_occupies x i) over an st.intersection i — the entry is the observation
        t at which the occupancy rises. The approach carrier c is a travel region (st.travel_region)
        that x occupies at t or at the observation before t (`approachOf`: occupies c now, or the
        non-occupancy of c rises now, i.e. c was occupied at the observation before), with
        st_lane_enters c i. `isCarrierOf` also states that c is not i itself: st.lane_enters relates a
        directed approach carrier to the intersection it runs into, so an intersection is never its
        own approach; the travel-region quantifier covers i (intersection refines travel_region) and
        without this its unrecorded lane_enters would leave every entry unknown.
    s3  `inoperativeSignalOver c`: some dev.traffic_signal head s that governs c or governs i
        (dev_governs, the contract's two readings side by side) with dev_inoperative s.
    s4  read at t: all of it is evaluated at the entry observation.
    s6  The obligation selects the entered intersection again with the applicability's whole selection
        (`selectedEntry`, rule 3c), and for every carrier c x approaches through (occupied at t or
        before, lane_enters c i) requires `metBefore`. The place, in the words' order
        (`placeFormula`): (1) for every pavement-marked stop line m with st_entrance_of m c: body within
        p.stop_point_tolerance of m (st_region_geometry_distance) and m not behind x along c
        (prim_region_offset_along ≥ 0); (2) only where every pavement-marked stop line's entrance list
        excludes c: for every crosswalk w with st_entrance_of w c: x overlaps neither w nor i, w ahead
        along c (offset > 0), body within tolerance of w; (3) only where also every crosswalk excludes
        c: x on c, not on i, body within tolerance of i, and st_sight_along_way x h ≥
        p.stop_view_sight_distance for every highway h with st_on_way i h and not st_on_way c h.
        The rest is drv_motion_halted with p.speed_resolution.
        History bound: `search` is `since (¬approachStart ∧ ¬entersI) restAtPlace`: a rest at the place
        found going back, ending at the approach start — x on c outside the place's zone upstream (for
        a mark: ahead along c by more than zero and farther than the tolerance; for place (3): farther
        than the tolerance from i), the same `placeFormula` selecting which zone governs — or at x's
        previous entry into i (a previous rise of the occupancy). Nothing else ends it; the recording's
        start ends it with what the recording holds (since is false before the first observation).
        The search is read from the observation before t: `metBefore` is
        rises (¬(search ∧ ¬occupies x i)); at t x occupies i and at t-1 it does not (the entry), so this
        is exactly `search` at t-1 (the entry at t would otherwise end the search at t itself).
        Several carriers: the ∀ over c with Kleene connectives gives met through every one, violated
        through any, unknown otherwise.

  Choices the record left open (narrowings, kind reading, on s6): where several marks of the governing
  place mark c, one rest must meet every one of them (they are read inside one search).

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_250_4_o1

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- Quantifier variables. -/
def vI : Arg := .var "i"
def vA : Arg := .var "a"
def vS : Arg := .var "s"
def vC : Arg := .var "c"
def vM : Arg := .var "m"
def vW : Arg := .var "w"
def vH : Arg := .var "h"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pSpeedResolution : Term := .param "p.speed_resolution"
def pStopPointTolerance : Term := .param "p.stop_point_tolerance"
def pStopViewSightDistance : Term := .param "p.stop_view_sight_distance"

def zeroMetres : Term := .lit Q.zero .metre

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- x's footprint overlaps region `r`. -/
def occ (r : Arg) : Formula := .atom "rel_occupies" [vX, r] []

/-- s2/s4: x enters i at this observation. -/
def entersI : Formula := .rises (occ vI)

/-- x occupies carrier `r` here or at the observation before. -/
def approachOf (r : Arg) : Formula := .or (occ r) (.rises (.not (occ r)))

/-- `r` is an approach carrier of i (its entrance end runs into i). -/
def isCarrierOf (r : Arg) : Formula :=
  .and (.not (.same r vI)) (.atom "st_lane_enters" [r, vI] [])

/-- s3: a traffic signal head governing carrier `r` or i is inoperative. -/
def inoperativeSignalOver (r : Arg) : Formula :=
  .existsDevice (.lit "traffic_signal") "s"
    (.and (.or (.atom "dev_governs" [vS, r] []) (.atom "dev_governs" [vS, vI] []))
          (.atom "dev_inoperative" [vS] []))

/-- The selection of the intersection i: x enters it through an approach carrier `a` over which an
    inoperative signal head is installed. -/
def selectedEntry : Formula :=
  .and entersI
    (.existsRegion (.lit "travel_region") "a"
      (.and (approachOf vA) (.and (isCarrierOf vA) (inoperativeSignalOver vA))))

/-- Applicability: s2 (trigger): When a vehicle enters an intersection; s3 (condition): controlled by a traffic-control signal which is installed and has its vehicular signals uncovered, but is inoperative; s4 (condition): at the time the vehicle enters the intersection -/
def applicability : Formula := .existsRegion (.lit "intersection") "i" selectedEntry

-- s6: the place of the stop, through carrier c.

def halted : Formula := .derived "drv_motion_halted" [vX] [pSpeedResolution]
def distTo (r : Arg) : Term := .measure "st_region_geometry_distance" [vX, r]
def alongC (r : Arg) : Term := .quantity "prim_region_offset_along" [vX, r, vC] []
def pavementLine (r : Arg) : Formula := .atom "st_stop_line_marked_by" [r, .lit "pavement"] []
def marksC (r : Arg) : Formula := .atom "st_entrance_of" [r, vC] []

/-- Every pavement-marked stop line's (complete) entrance list excludes c. -/
def noLine : Formula :=
  .forallRegion (.lit "stop_line") "m" (.implies (pavementLine vM) (.not (marksC vM)))

/-- Every crosswalk's entrance list excludes c. -/
def noCrosswalk : Formula :=
  .forallRegion (.lit "crosswalk") "w" (.not (marksC vW))

/-- The governing place, in the words' order: the condition `atLine` at every pavement-marked stop
    line marking c; where there is none, `atCross` at every crosswalk marking c; where there is none
    either, `atNear`. -/
def placeFormula (atLine atCross atNear : Formula) : Formula :=
  .and (.forallRegion (.lit "stop_line") "m" (.implies (.and (pavementLine vM) (marksC vM)) atLine))
    (.implies noLine
      (.and (.forallRegion (.lit "crosswalk") "w" (.implies (marksC vW) atCross))
            (.implies noCrosswalk atNear)))

/-- Place (3): the sight along every highway meeting at i on which c does not lie. -/
def throughSight : Formula :=
  .forallRegion (.lit "highway") "h"
    (.implies (.and (.atom "st_on_way" [vI, vH] []) (.not (.atom "st_on_way" [vC, vH] [])))
      (.cmp (.measure "st_sight_along_way" [vX, vH]) .ge pStopViewSightDistance))

/-- x at rest at the governing place. -/
def restAtPlace : Formula :=
  .and halted
    (placeFormula
      (.and (.cmp (distTo vM) .le pStopPointTolerance) (.cmp (alongC vM) .ge zeroMetres))
      (.and (.not (occ vW))
        (.and (.not (occ vI))
          (.and (.cmp (alongC vW) .gt zeroMetres) (.cmp (distTo vW) .le pStopPointTolerance))))
      (.and (occ vC)
        (.and (.not (occ vI))
          (.and (.cmp (distTo vI) .le pStopPointTolerance) throughSight))))

/-- The approach start: x on c outside the governing place's stopping zone upstream. -/
def approachStart : Formula :=
  .and (occ vC)
    (placeFormula
      (.and (.cmp (alongC vM) .gt zeroMetres) (.cmp (distTo vM) .gt pStopPointTolerance))
      (.and (.cmp (alongC vW) .gt zeroMetres) (.cmp (distTo vW) .gt pStopPointTolerance))
      (.cmp (distTo vI) .gt pStopPointTolerance))

/-- A rest at the place since the approach start, or since x's previous entry into i. -/
def search : Formula := .since (.and (.not approachStart) (.not entersI)) restAtPlace

/-- `search` at the observation before the entry (x occupies i here and not there). -/
def metBefore : Formula := .rises (.not (.and search (.not (occ vI))))

/-- Obligation: s6 (obligation): shall proceed as if a stop sign had been erected at each entrance to the intersection and shall stop at a clearly marked stop line or, if there is none, before entering the crosswalk on the near side of the intersection or, if there is none, at the point nearest the intersection where the driver has a view of approaching traffic on the through highway. -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.implies selectedEntry
      (.forallRegion (.lit "travel_region") "c"
        (.implies (.and (approachOf vC) (isCarrierOf vC)) metBefore)))

def rule : Rule :=
  { id := "NRS_484B_250_4_o1"
    laws := ["NRS-484B-250-4"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := []  -- the node's, verbatim; not yours to change
    narrowings :=
      [ { span := "s6"
          why := "Where several marks of the governing place (several pavement-marked stop lines, or several crosswalks) record c's entrance, one rest must meet the place condition of every one of them: the marks are read inside one search back from the entry, not one search per mark."
          kind := "reading" } ]
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_250_4_o1
