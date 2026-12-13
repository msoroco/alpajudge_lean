/-
  drv.motion.heading_left_or_reversed_from_carrier — The direction road user x points (kin.heading) has turned to the left of, or reversed from, the designated direction of travel of region r (st.lane_direction): the cosine of the angle between them is below the formal turn_cosine, and either the heading lies to the left of the direction (counter-clockwise from it) or the cosine is below the negative of turn_cosine (pointing against it). False where the cosine is at least turn_cosine, or where the heading lies to the right of the direction with the cosine at least the negative of turn_cosine; unknown where the heading or the direction is not observed. A state at one observation, measured against the carrier's own direction so that a bend of the road does not count. Not denoted: a right turn, a lane change within turn_cosine, or travel against the direction, which the velocity shows (a road user may point one way and roll the other).

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    The direction road user x points (kin.heading): atoms ['kin.heading'], concepts []
    the designated direction of travel of region r (st.lane_direction): atoms ['st.lane_direction'], concepts []

  How each is written:
    kin.heading: `kin_heading` measured at x, components "x" and "y" (read normalised).
    st.lane_direction: `st_lane_direction` measured at r, components "x" and "y" (read normalised).
    the cosine of the angle between them: the dot product hx·dx + hy·dy.
    to the left of the direction (counter-clockwise from it): the cross product
      dx·hy − dy·hx strictly above zero.
    The body: cosine < turn_cosine ∧ (cross > 0 ∨ cosine < −turn_cosine). Where either vector is
    unobserved every comparison reads unknown, so the body is unknown.

  Choices the contract did not dictate: none. The only literal is zero (the sign test of the
  cross product), written through `Units.ratio`.

  No magnitude below is this file's own: parameters are formals the caller fills.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.heading_left_or_reversed_from_carrier

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"
def aR : Arg := .var "r"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pTurnCosine : Term := .param "turn_cosine"

/-- The components of x's heading and of r's designated direction, each read normalised (world
    frame, +x east, +y north). -/
def hx : Term := .measure "kin_heading" [aX, .lit "x"]
def hy : Term := .measure "kin_heading" [aX, .lit "y"]
def dx : Term := .measure "st_lane_direction" [aR, .lit "x"]
def dy : Term := .measure "st_lane_direction" [aR, .lit "y"]

/-- The cosine of the angle between the heading and the direction: their dot product. -/
def cosine : Term := .add (.mul hx dx) (.mul hy dy)

/-- The sine of the angle from the direction to the heading, counter-clockwise positive: the
    cross product direction × heading. Positive where the heading lies to the left of the
    direction. -/
def leftSine : Term := .sub (.mul dx hy) (.mul dy hx)

def zero : Term := .lit (Units.ratio 0 1) .ratio

/-- The cosine below turn_cosine, and either the heading to the left of the direction or the
    cosine below the negative of turn_cosine. -/
def body : Formula :=
  .and (.cmp cosine .lt pTurnCosine)
    (.or (.cmp leftSine .gt zero)
         (.cmp cosine .lt (.neg pTurnCosine)))

def concept : Concept :=
  { id := "drv.motion.heading_left_or_reversed_from_carrier"
    contract := "The direction road user x points (kin.heading) has turned to the left of, or reversed from, the designated direction of travel of region r (st.lane_direction): the cosine of the angle between them is below the formal turn_cosine, and either the heading lies to the left of the direction (counter-clockwise from it) or the cosine is below the negative of turn_cosine (pointing against it). False where the cosine is at least turn_cosine, or where the heading lies to the right of the direction with the cosine at least the negative of turn_cosine; unknown where the heading or the direction is not observed. A state at one observation, measured against the carrier's own direction so that a bend of the road does not count. Not denoted: a right turn, a lane change within turn_cosine, or travel against the direction, which the velocity shows (a road user may point one way and roll the other)."
    definition := none
    args := [("x", .track), ("r", .region)]
    params := [⟨"turn_cosine", .ratio⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.heading_left_or_reversed_from_carrier
