/-
  drv.motion.yawing_left — Road user x's heading is turning to the left at an observation: the direction its body points rotates counter-clockwise. It holds where x's yaw rate (kin.yaw_rate, deg/s, positive when the heading turns to the left) exceeds the formal yaw_tolerance, the source's resolution below which a yaw rate counts as none; it is false where the yaw rate is at most the tolerance (heading steady, or turning to the right), and unknown where the yaw rate is not observed. A state at one observation. Not denoted: a turn to the right, a turn completed or begun at another observation, a turn onto another way, or the curvature of the road (a road user following a leftward bend yaws to the left too; the caller states where the turning must take place).

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    x's yaw rate (kin.yaw_rate, deg/s, positive when the heading turns to the left) exceeds the formal yaw_tolerance: atoms ['kin.yaw_rate'], concepts []

  Written: `kin_yaw_rate x > yaw_tolerance` (`CmpOp.gt`). "exceeds" is strict, matching the
  contract's "false where the yaw rate is at most the tolerance". A negative yaw rate (turning
  right) is below any non-negative tolerance and so false; a missing yaw rate makes the comparison
  unknown. No choice was left open: no narrowing.

  No magnitude below is this file's own: parameters are formals the caller fills.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.yawing_left

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pYawTolerance : Term := .param "yaw_tolerance"

/-- x's yaw rate (kin.yaw_rate, deg/s, left positive) exceeds the formal yaw_tolerance: strictly
    greater, so a yaw rate at the tolerance, below it, or negative (a right turn) is false, and an
    unobserved yaw rate leaves the comparison unknown. -/
def body : Formula :=
  .cmp (.measure "kin_yaw_rate" [aX]) .gt pYawTolerance

def concept : Concept :=
  { id := "drv.motion.yawing_left"
    contract := "Road user x's heading is turning to the left at an observation: the direction its body points rotates counter-clockwise. It holds where x's yaw rate (kin.yaw_rate, deg/s, positive when the heading turns to the left) exceeds the formal yaw_tolerance, the source's resolution below which a yaw rate counts as none; it is false where the yaw rate is at most the tolerance (heading steady, or turning to the right), and unknown where the yaw rate is not observed. A state at one observation. Not denoted: a turn to the right, a turn completed or begun at another observation, a turn onto another way, or the curvature of the road (a road user following a leftward bend yaws to the left too; the caller states where the turning must take place)."
    definition := none
    args := [("x", .track)]
    params := [⟨"yaw_tolerance", .degreePerSecond⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.yawing_left
