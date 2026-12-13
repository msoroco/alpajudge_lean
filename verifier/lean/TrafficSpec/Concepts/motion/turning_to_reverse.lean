/-
  drv.motion.turning_to_reverse — Road user x is under way in a turn that brings it to point against the lane or roadway it is on. It holds at an observation where x is turning (drv.motion.turning with yaw_tolerance), points against the designated direction of no lane or roadway its footprint overlaps (rel.occupies on st.lane or st.roadway; drv.motion.heading_against_carrier with reverse_cosine), and at some observation of the window of length `window` ahead (kin.time) its footprint overlaps a lane or roadway against whose designated direction it points, x turning at every observation from this one until that one. It holds at each observation of such a turn before x points against the carrier, not at the observations after. False where x is not turning, where it already points against a lane or roadway it overlaps, or where within the window it reaches no such heading while still turning; unknown where an occupancy, a heading, a direction or a yaw rate that could decide it is not observed, or where the trace ends within the window. The lanes and roadways read are every lane or roadway of the scene whose region x's footprint overlaps. Not denoted: a road user following a bend of the road, however far its heading turns (it points along the lane it is on); a turn that ends before x points against a lane or roadway it overlaps (a left or right turn onto another way); a road user that points against its lane without turning (driving the wrong way); a turn whose yaw pauses before the reversal, of which only the last continuous sweep is recognised.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    x is turning: atoms [], concepts ['drv.motion.turning']
    points against the designated direction: atoms [], concepts ['drv.motion.heading_against_carrier']
    its footprint overlaps a lane or roadway: atoms ['rel.occupies', 'st.lane', 'st.roadway'], concepts []
    the window of length `window` ahead: atoms ['kin.time'], concepts []

  No magnitude below is this file's own: parameters are formals the caller fills.

  The writing:
    turning(x) ∧ ¬ against ∧ untilWithin .time window x (turning(x)) against
  with  against := (∃ lane l. rel_occupies x l ∧ heading_against_carrier x l)
                 ∨ (∃ roadway w. rel_occupies x w ∧ heading_against_carrier x w).
  "points against the designated direction of no lane or roadway its footprint overlaps" is the
  negation of `against`; the lanes and roadways ranged over are every one of the scene (the
  contract's own range), each counted only where x's footprint overlaps it. "x turning at every
  observation from this one until that one" is the φ of untilWithin (every observation before the
  one where `against` holds). Core's finite-trace policy makes a window cut by the end of the
  recording false rather than unknown where no such observation occurs (Semantics: "within /
  untilWithin are true on a witness, false where none occurs up to the last observation"); the
  body cannot change that policy and does not try to.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.turning_to_reverse

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pYawTolerance : Term := .param "yaw_tolerance"
def pReverseCosine : Term := .param "reverse_cosine"
def pWindow : Term := .param "window"

/-- "x is turning": the accepted concept on x with the formal yaw_tolerance. -/
def turning : Formula := .derived "drv_motion_turning" [aX] [pYawTolerance]

/-- "x's footprint overlaps region `v` and x points against its designated direction". -/
def againstOccupied (v : String) : Formula :=
  .and (.atom "rel_occupies" [aX, .var v] [])
       (.derived "drv_motion_heading_against_carrier" [aX, .var v] [pReverseCosine])

/-- "its footprint overlaps a lane or roadway against whose designated direction it points":
    some lane, or some roadway, of the scene that x's footprint overlaps and against whose
    direction x points. -/
def againstCarrier : Formula :=
  .or (.existsRegion (.lit "lane") "l" (againstOccupied "l"))
      (.existsRegion (.lit "roadway") "w" (againstOccupied "w"))

/-- Turning here, pointing against no lane or roadway overlapped here, and within the window
    ahead (kin.time) pointing against an overlapped lane or roadway, turning at every observation
    before that one. -/
def body : Formula :=
  .and turning
    (.and (.not againstCarrier)
          (.untilWithin .time pWindow "x" turning againstCarrier))

def concept : Concept :=
  { id := "drv.motion.turning_to_reverse"
    contract := "Road user x is under way in a turn that brings it to point against the lane or roadway it is on. It holds at an observation where x is turning (drv.motion.turning with yaw_tolerance), points against the designated direction of no lane or roadway its footprint overlaps (rel.occupies on st.lane or st.roadway; drv.motion.heading_against_carrier with reverse_cosine), and at some observation of the window of length `window` ahead (kin.time) its footprint overlaps a lane or roadway against whose designated direction it points, x turning at every observation from this one until that one. It holds at each observation of such a turn before x points against the carrier, not at the observations after. False where x is not turning, where it already points against a lane or roadway it overlaps, or where within the window it reaches no such heading while still turning; unknown where an occupancy, a heading, a direction or a yaw rate that could decide it is not observed, or where the trace ends within the window. The lanes and roadways read are every lane or roadway of the scene whose region x's footprint overlaps. Not denoted: a road user following a bend of the road, however far its heading turns (it points along the lane it is on); a turn that ends before x points against a lane or roadway it overlaps (a left or right turn onto another way); a road user that points against its lane without turning (driving the wrong way); a turn whose yaw pauses before the reversal, of which only the last continuous sweep is recognised."
    definition := none
    args := [("x", .track)]
    params := [⟨"yaw_tolerance", .degreePerSecond⟩, ⟨"reverse_cosine", .ratio⟩, ⟨"window", .second⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.turning_to_reverse
