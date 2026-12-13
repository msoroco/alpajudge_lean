/-
  drv.motion.backing — Road user x moves backward at an observation: the component of its velocity (kin.velocity, m/s, world frame) along the direction its body points (kin.heading) is below the negative of the formal speed_tolerance. It is false where that component is at least the negative of the tolerance (x moving forward, at rest, or moving sideways within the tolerance), and unknown where the velocity or the heading is not observed. A state at one observation. Not denoted: the gear selected (a vehicle in reverse gear may stand or roll forward, one in a forward gear may roll back), a reversing lamp, or a turn.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    the component of its velocity (kin.velocity, m/s, world frame) along the direction its body points (kin.heading): atoms ['kin.velocity', 'kin.heading'], concepts []
    is below the negative of the formal speed_tolerance: atoms [], concepts []

  No magnitude below is this file's own: parameters are formals the caller fills.

  The writing (the record's own justification, followed as stated):
    d  := vx·hx + vy·hy        (kin_velocity · kin_heading, components "x" and "y")
    h2 := hx·hx + hy·hy        (the heading as read, dotted with itself: f², f ≥ 1)
    body := d < 0 ∧ d·d > speed_tolerance² · h2
  kin.heading is read as the unit vector times a factor f in [1, 1 + 2·10⁻⁶), so d is the
  component along the body's direction times f; f > 0 cancels from both inequalities, which then
  state "component < 0 and component² > tolerance²", i.e. component < −tolerance for the
  non-negative resolution the parameter denotes. The comparison is strict: a component equal to
  −tolerance reads false, as the contract states. No division, no square root, no measured
  divisor. With either atom unobserved every term is unknown, and so is the body. kin.gear is not
  read. The only literal is zero (m/s). No reading was chosen beyond the record's: no narrowing.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.backing

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pSpeedTolerance : Term := .param "speed_tolerance"

/-- Zero, in the unit of a speed. -/
def zeroSpeed : Term := .lit (Units.metresPerSecond 0) .metrePerSecond

/-- A component of x's velocity as read (kin.velocity, m/s, world frame). -/
def vel (c : String) : Term := .measure "kin_velocity" [aX, .lit c]

/-- A component of x's heading as read (kin.heading: the unit vector times a factor f ≥ 1). -/
def hdg (c : String) : Term := .measure "kin_heading" [aX, .lit c]

/-- d: the velocity dotted with the heading as read, the component along the body's direction
    times f. -/
def dotVH : Term := .add (.mul (vel "x") (hdg "x")) (.mul (vel "y") (hdg "y"))

/-- h2: the heading as read dotted with itself, f². -/
def headingSq : Term := .add (.mul (hdg "x") (hdg "x")) (.mul (hdg "y") (hdg "y"))

/-- "the component … is below the negative of speed_tolerance": d < 0 and d² > tol² · h2. With
    f > 0 cancelling from both, this is component < 0 and component² > tol², which for a
    non-negative tolerance is component < −tol; a component equal to −tol reads false. -/
def body : Formula :=
  .and (.cmp dotVH .lt zeroSpeed)
       (.cmp (.mul dotVH dotVH) .gt
             (.mul (.mul pSpeedTolerance pSpeedTolerance) headingSq))

def concept : Concept :=
  { id := "drv.motion.backing"
    contract := "Road user x moves backward at an observation: the component of its velocity (kin.velocity, m/s, world frame) along the direction its body points (kin.heading) is below the negative of the formal speed_tolerance. It is false where that component is at least the negative of the tolerance (x moving forward, at rest, or moving sideways within the tolerance), and unknown where the velocity or the heading is not observed. A state at one observation. Not denoted: the gear selected (a vehicle in reverse gear may stand or roll forward, one in a forward gear may roll back), a reversing lamp, or a turn."
    definition := none
    args := [("x", .track)]
    params := [⟨"speed_tolerance", .metrePerSecond⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.backing
