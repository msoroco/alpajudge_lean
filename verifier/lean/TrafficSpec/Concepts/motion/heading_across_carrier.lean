/-
  drv.motion.heading_across_carrier — The component of road user x's heading across the designated direction of travel of region r (unit 1, left positive): the two-dimensional cross product of r's direction (st.lane_direction) and x's heading (kin.heading), both read normalised as their contracts state, which is the sine of the angle from the direction to the heading, counter-clockwise positive. It is positive where x points to the left of r's direction, negative where x points to the right of it, and zero where x points along it or exactly against it. Unknown where the heading or the direction is not observed (a zero vector included) or r carries no direction. A value at one observation; it does not establish that x occupies r, which the caller states. Not denoted: the direction of x's motion (its velocity), its rate of turning (kin.yaw_rate), the curvature of the road, or a lateral offset within the lane.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    the designated direction of travel of region r: atoms ['st.lane_direction'], concepts []
    x's heading: atoms ['kin.heading'], concepts []

  No magnitude below is this file's own: parameters are formals the caller fills.

  Written: r's direction is `st_lane_direction r` read by its x and y components, x's heading is
  `kin_heading x` read by its components (both normalised by Core as their contracts state); the
  value is dirX·headY − dirY·headX. No choice was left open: no narrowing.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.heading_across_carrier

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"
def aR : Arg := .var "r"

/-- r's designated direction of travel, normalised (`st_lane_direction`), by component. -/
def dirX : Term := .measure "st_lane_direction" [aR, .lit "x"]
def dirY : Term := .measure "st_lane_direction" [aR, .lit "y"]

/-- x's heading, normalised (`kin_heading`), by component. -/
def headX : Term := .measure "kin_heading" [aX, .lit "x"]
def headY : Term := .measure "kin_heading" [aX, .lit "y"]

/-- The two-dimensional cross product direction × heading: dirX·headY − dirY·headX, the sine of the
    angle from r's direction to x's heading, counter-clockwise (left) positive. Each factor is
    unknown where its atom is unobserved or a zero vector, so the value is too. -/
def body : Term := .sub (.mul dirX headY) (.mul dirY headX)

def concept : Concept :=
  { id := "drv.motion.heading_across_carrier"
    contract := "The component of road user x's heading across the designated direction of travel of region r (unit 1, left positive): the two-dimensional cross product of r's direction (st.lane_direction) and x's heading (kin.heading), both read normalised as their contracts state, which is the sine of the angle from the direction to the heading, counter-clockwise positive. It is positive where x points to the left of r's direction, negative where x points to the right of it, and zero where x points along it or exactly against it. Unknown where the heading or the direction is not observed (a zero vector included) or r carries no direction. A value at one observation; it does not establish that x occupies r, which the caller states. Not denoted: the direction of x's motion (its velocity), its rate of turning (kin.yaw_rate), the curvature of the road, or a lateral offset within the lane."
    definition := none
    args := [("x", .track), ("r", .region)]
    params := []
    body := .quantity body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.heading_across_carrier
