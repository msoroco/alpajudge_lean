/-
  NRS_484B_407 — NRS-484B-407

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (subject): A vehicle
    s2 (obligation): shall not be turned so as to proceed in the opposite direction
    s3 (condition): upon any curve,
    s4 (standard): or upon the approach to or near the crest of a grade,
    s5 (condition): where such vehicle cannot be seen by the driver of any other vehicle approaching from either direction within 500 feet.

  Elements (span → atoms, derived):
    s1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s2: atoms ['rel.occupies', 'st.lane', 'st.roadway', 'kin.time'], derived ['drv.motion.turning_to_reverse', 'drv.motion.turning', 'drv.motion.heading_against_carrier']
    s3: atoms ['st.curvature'], derived []
    s5: atoms ['st.sight_distance'], derived []

  Literals the text states (each written through its Units constructor):
    s5: 500 ft — 500 feet

  No magnitude below is this file's own: parameters name the reading, literals are the text's.

  How each span is written:
    s1: the binder class is `ru_aggregate x "DEF-NRS-484A-320::vehicle"`.
    s2: the obligation is the negation of drv.motion.turning_to_reverse(x; p.yaw_rate_resolution,
        p.reversal_heading_cos, p.reversal_turn_window), read at every observation (the concept holds
        at each observation of the turn before the reversal).
    s3: st_curvature at x > p.curvature_resolution.
    s4: (the operationalization) some crest region c with st_region_geometry_distance(x, c) ≤
        p.crest_proximity; s3 and s4 are alternatives (".. upon any curve, or upon the approach ..").
    s5: st_sight_distance < 500 ft (Units.feet 500). Core's st_sight_distance is a region's value, so
        "the sight distance at x" is read on the places x is at: a lane or a roadway x's footprint
        overlaps (rel_occupies, st.lane, st.roadway — the record's own carriers of s2), some such
        region carrying a sight distance below 500 ft. Both kinds the record claims are read, no
        other kind is added; this is how the region-valued atom is placed at x, not a narrowing of
        the condition.
    Applicability: (s3 ∨ s4) ∧ s5.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_407

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pCrestProximity : Term := .param "p.crest_proximity"
def pCurvatureResolution : Term := .param "p.curvature_resolution"
def pReversalHeadingCos : Term := .param "p.reversal_heading_cos"
def pReversalTurnWindow : Term := .param "p.reversal_turn_window"
def pYawRateResolution : Term := .param "p.yaw_rate_resolution"

def zeroMetres : Term := .lit Q.zero .metre

/-- The text's literal: 500 feet (s5). -/
def sightLimit : Term := .lit (Units.feet 500) .metre

/-- s1: x is a vehicle — the admitted aggregate, claimed whole. -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- s3: upon any curve — the road's horizontal curvature at x stands clear of zero. -/
def onCurve : Formula :=
  .cmp (.measure "st_curvature" [vX]) .gt pCurvatureResolution

/-- s4 (operationalization): on the approach to or near the crest of a grade — some crest region
    lies within p.crest_proximity ground distance of x's body. -/
def nearCrest : Formula :=
  .existsRegion (.lit "crest") "c"
    (.cmp (.measure "st_region_geometry_distance" [vX, .var "c"]) .le pCrestProximity)

/-- s5: x cannot be seen within 500 ft — the sight distance of the place x is at (a lane or a
    roadway its footprint overlaps; `st_sight_distance` is a region's value) is below 500 ft. -/
def sightBelow (kind : String) (v : String) : Formula :=
  .existsRegion (.lit kind) v
    (.and (.atom "rel_occupies" [vX, .var v] [])
          (.cmp (.measure "st_sight_distance" [.var v]) .lt sightLimit))

def limitedSight : Formula :=
  .or (sightBelow "lane" "l") (sightBelow "roadway" "w")

/-- Applicability: (s3 or s4) and s5. -/
def applicability : Formula :=
  .and (.or onCurve nearCrest) limitedSight

/-- s2, component: x points against the designated direction of a carrier of the kind its
    footprint overlaps. -/
def againstOccupied (kind : String) (v : String) : Formula :=
  .existsRegion (.lit kind) v
    (.and (.atom "rel_occupies" [vX, .var v] [])
          (.derived "drv_motion_heading_against_carrier" [vX, .var v] [pReversalHeadingCos]))

/-- s2: x is under way in a turn to proceed in the opposite direction — turning
    (drv.motion.turning), not yet pointing against a lane or roadway it overlaps
    (drv.motion.heading_against_carrier), and the turn reaching that heading within the window ahead
    (drv.motion.turning_to_reverse). The first two conjuncts are the components the record's
    justification names; the concept's contract already requires them where it holds. -/
def turnedToReverse : Formula :=
  .and (.derived "drv_motion_turning" [vX] [pYawRateResolution])
    (.and (.not (againstOccupied "lane" "l"))
      (.and (.not (againstOccupied "roadway" "w"))
        (.derived "drv_motion_turning_to_reverse" [vX]
          [pYawRateResolution, pReversalHeadingCos, pReversalTurnWindow])))

/-- Obligation, s2: x is not under way in a turn to proceed in the opposite direction. -/
def obligation : Formula := .not turnedToReverse

def rule : Rule :=
  { id := "NRS_484B_407"
    laws := ["NRS-484B-407"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "upon the approach to or near the crest of a grade"
          concepts := ["st.crest", "st.region_geometry"]
          params := ["p.crest_proximity"]
          convention := "crest vicinity: a place within p.crest_proximity ground distance of a crest region counts as near it or on its approach; the reach covers the portion of a crest vertical curve over which the crest limits the view ahead (AASHTO crest vertical curve lengths). st.crest 'the place on a roadway's longitudinal profile where the slope changes from rising to falling ... carried as a region', its distance from x's body read through st.region_geometry ('the ground distance from a road user's body outline to it')."
          surrogate := false } ]
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_407
