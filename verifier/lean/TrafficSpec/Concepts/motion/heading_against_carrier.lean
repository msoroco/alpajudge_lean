/-
  drv.motion.heading_against_carrier — Road user x points against the designated direction of travel of region r at an observation: the cosine of the angle between x's heading (kin.heading) and r's direction (st.lane_direction), both read normalised, is below the negative of the formal reverse_cosine. False where that cosine is at least the negative of reverse_cosine; unknown where the heading or the direction is not observed (a zero vector included) or r carries no direction. A state at one observation; it does not establish that x occupies r, which the caller states. Not denoted: travel against the direction, which the velocity shows (a backing vehicle points one way and moves the other), a turn, or how x came to point that way.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    x's heading: atoms ['kin.heading'], concepts []
    r's direction: atoms ['st.lane_direction'], concepts []

  No magnitude below is this file's own: parameters are formals the caller fills.

  Writing: the cosine of the angle between two normalised vectors is their dot product,
  hx·dx + hy·dy, each component read through the vector atom's "x"/"y" selector (both atoms are
  read normalised by Core, a zero vector unknown). The body is that sum compared `lt` with
  `-reverse_cosine`: true below, false at or above, unknown where either component is not read
  (heading unobserved, r carrying no direction). Occupancy of r is not stated (the caller's).
  No choice was left open beyond this; no narrowing is declared.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.heading_against_carrier

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"
def aR : Arg := .var "r"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pReverseCosine : Term := .param "reverse_cosine"

/-- x's heading, read normalised (`kin_heading` returns the unit vector), by component. -/
def headingX : Term := .measure "kin_heading" [aX, .lit "x"]
def headingY : Term := .measure "kin_heading" [aX, .lit "y"]

/-- r's direction, read normalised (`st_lane_direction` returns the unit vector), by component. -/
def directionX : Term := .measure "st_lane_direction" [aR, .lit "x"]
def directionY : Term := .measure "st_lane_direction" [aR, .lit "y"]

/-- The cosine of the angle between the two normalised vectors: their dot product. -/
def cosine : Term := .add (.mul headingX directionX) (.mul headingY directionY)

/-- The cosine is below the negative of `reverse_cosine`; unknown where either vector is unread. -/
def body : Formula := .cmp cosine .lt (.neg pReverseCosine)

def concept : Concept :=
  { id := "drv.motion.heading_against_carrier"
    contract := "Road user x points against the designated direction of travel of region r at an observation: the cosine of the angle between x's heading (kin.heading) and r's direction (st.lane_direction), both read normalised, is below the negative of the formal reverse_cosine. False where that cosine is at least the negative of reverse_cosine; unknown where the heading or the direction is not observed (a zero vector included) or r carries no direction. A state at one observation; it does not establish that x occupies r, which the caller states. Not denoted: travel against the direction, which the velocity shows (a backing vehicle points one way and moves the other), a turn, or how x came to point that way."
    definition := none
    args := [("x", .track), ("r", .region)]
    params := [⟨"reverse_cosine", .ratio⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.heading_against_carrier
