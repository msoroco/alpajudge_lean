/-
  drv.motion.turning — Road user x's heading is changing at an observation, to either hand: the magnitude of its yaw rate (kin.yaw_rate, deg/s) exceeds the formal yaw_tolerance, the source's resolution below which a yaw rate counts as none. It is false where the magnitude is at most the tolerance, and unknown where the yaw rate is not observed. A state at one observation. Not denoted: a completed turn, a turn onto another way, or the curvature of the road (a road user following a bend yaws too; the caller states where the turning must take place).

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    the magnitude of its yaw rate (kin.yaw_rate, deg/s): atoms ['kin.yaw_rate'], concepts []

    written as `|kin_yaw_rate x| > yaw_tolerance` (`Term.abs` for "to either hand", `gt` for
    "exceeds", so a magnitude equal to the tolerance is false, as the contract says "at most").

  No choice was left open by the contract: no narrowing.

  No magnitude below is this file's own: parameters are formals the caller fills.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.turning

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pYawTolerance : Term := .param "yaw_tolerance"

/-- |yaw rate of x| > yaw_tolerance: true where the magnitude exceeds the tolerance, false where it
    is at most the tolerance, unknown where `kin_yaw_rate` is unobserved (the comparison inherits
    the atom's absence). The absolute value covers "to either hand". -/
def body : Formula :=
  .cmp (.abs (.measure "kin_yaw_rate" [aX])) .gt pYawTolerance

def concept : Concept :=
  { id := "drv.motion.turning"
    contract := "Road user x's heading is changing at an observation, to either hand: the magnitude of its yaw rate (kin.yaw_rate, deg/s) exceeds the formal yaw_tolerance, the source's resolution below which a yaw rate counts as none. It is false where the magnitude is at most the tolerance, and unknown where the yaw rate is not observed. A state at one observation. Not denoted: a completed turn, a turn onto another way, or the curvature of the road (a road user following a bend yaws too; the caller states where the turning must take place)."
    definition := none
    args := [("x", .track)]
    params := [⟨"yaw_tolerance", .degreePerSecond⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.turning
