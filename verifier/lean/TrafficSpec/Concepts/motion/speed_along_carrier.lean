/-
  drv.motion.speed_along_carrier — The signed speed (m/s) of road user x along the designated direction of travel of region r: the component of x's velocity (kin.velocity, world frame) along r's direction (st.lane_direction, read normalised as its contract states), positive where x travels in the designated direction and negative where it travels against it. Unknown where the velocity or the direction is not observed, or r carries no direction. It does not establish that x occupies r, which the caller states. Not denoted: x's heading (a vehicle backing travels against its heading), or a lane change, which moves across the direction.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    the component of x's velocity (kin.velocity, world frame): atoms ['kin.velocity'], concepts []
    along r's direction (st.lane_direction, read normalised as its contract states): atoms ['st.lane_direction'], concepts []

  No magnitude below is this file's own: parameters are formals the caller fills.

  How the words are written:
    "the component of x's velocity ... along r's direction": the dot product of the velocity
      vector (`kin_velocity x`, components "x" and "y", world frame, m/s) with r's direction
      (`st_lane_direction r`, components "x" and "y"), vx·dx + vy·dy. Core reads the direction
      normalised (`Geom.unit`), as the atom's contract states, so the product is the signed
      component in m/s: positive with the designated direction, negative against it, zero across.
    "Unknown where the velocity or the direction is not observed, or r carries no direction":
      every component read is unknown where its field is `none` (or the direction is zero), and
      the arithmetic carries the unknown.
    The body does not read occupancy (left to the caller) nor the heading (not denoted).
  No choice beyond the contract's words was made: no narrowing.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.speed_along_carrier

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"
def aR : Arg := .var "r"

/-- A world-frame component ("x" east, "y" north) of x's velocity. -/
def vel (c : String) : Term := .measure "kin_velocity" [aX, .lit c]

/-- A world-frame component of r's designated direction, read normalised. -/
def dir (c : String) : Term := .measure "st_lane_direction" [aR, .lit c]

/-- The component of x's velocity along r's direction: vx·dx + vy·dy (m/s, signed). -/
def body : Term := .add (.mul (vel "x") (dir "x")) (.mul (vel "y") (dir "y"))

def concept : Concept :=
  { id := "drv.motion.speed_along_carrier"
    contract := "The signed speed (m/s) of road user x along the designated direction of travel of region r: the component of x's velocity (kin.velocity, world frame) along r's direction (st.lane_direction, read normalised as its contract states), positive where x travels in the designated direction and negative where it travels against it. Unknown where the velocity or the direction is not observed, or r carries no direction. It does not establish that x occupies r, which the caller states. Not denoted: x's heading (a vehicle backing travels against its heading), or a lane change, which moves across the direction."
    definition := none
    args := [("x", .track), ("r", .region)]
    params := []
    body := .quantity body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.speed_along_carrier
