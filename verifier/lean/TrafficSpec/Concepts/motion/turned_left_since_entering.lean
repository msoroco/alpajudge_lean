/-
  drv.motion.turned_left_since_entering — Road user x has turned to the left since it entered region r: the signed heading change of x (degrees, left positive, integrated from its yaw rate kin.yaw_rate), counted from the latest observation at which x's footprint began to overlap r (rel.occupies: overlapping there and not at the observation before), exceeds the formal min_turn_angle; max_step is the longest interval between consecutive observations integrated as one sample. False where that heading change is at most min_turn_angle (x went straight, turned to the right, or has not yet turned so far); unknown where x has not entered r in the trace, where an unknown occupancy could hide the entry, where an interval since the observation before the entry exceeds max_step, or where a yaw rate since then is missing. A heading change beyond a right angle (a turn that reverses the direction) still holds. It reads x's own heading, so a road that bends to the left within r counts as a turn to the left. It does not require that x still overlaps r. Not denoted: a turn to the right, a lane change outside r, or x's leaving r.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    the signed heading change of x (degrees, left positive, integrated from its yaw rate kin.yaw_rate): atoms ['kin.yaw_rate'], concepts []
    x's footprint began to overlap r: atoms ['rel.occupies'], concepts []

  No magnitude below is this file's own: parameters are formals the caller fills.

  How each element is written:
    - "x's footprint began to overlap r" (rel.occupies: overlapping there and not at the
      observation before) is `rises (rel_occupies x r)`: true exactly at an entry observation, false
      at the first observation of the trace (Semantics: `rises` is false there), unknown where the
      occupancy here or at the observation before is unknown.
    - "the signed heading change of x ... counted from the latest observation at which x's footprint
      began to overlap r" is `Term.headingSince "x" max_step (rises (rel_occupies x r))`: it counts
      from the latest definite rise of the entry, i.e. from the latest entry; it is undefined
      (unknown) where no entry has been observed in the trace — including where x overlaps r from
      the first observation, which the contract names as "x has not entered r in the trace" — unknown
      where an unknown occupancy could hide the entry, where an interval from the observation before
      the entry exceeds max_step, or where a yaw rate since then is missing. Leaving r does not end
      it ("It does not require that x still overlaps r").
    - "exceeds the formal min_turn_angle" is `cmp … gt (param min_turn_angle)`; false where the
      change is at most min_turn_angle (straight, to the right, or not yet so far).
  Choices the contract left open: none. Entry is written with `rises` rather than with the bare
  occupancy because the contract defines the onset as a rise and asks for unknown where x has not
  entered r in the trace (the bare occupancy would count from the first observation where x is in r
  from the start).
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.turned_left_since_entering

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"
def aR : Arg := .var "r"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pMinTurnAngle : Term := .param "min_turn_angle"
def pMaxStep : Term := .param "max_step"

/-- x's footprint begins to overlap r here: overlapping here and not at the observation before. -/
def entered : Formula := .rises (.atom "rel_occupies" [aX, aR] [])

/-- The signed heading change of x (deg, left positive) since its latest entry into r. -/
def turnSinceEntry : Term := .headingSince "x" pMaxStep entered

/-- That heading change exceeds min_turn_angle. -/
def body : Formula := .cmp turnSinceEntry .gt pMinTurnAngle

def concept : Concept :=
  { id := "drv.motion.turned_left_since_entering"
    contract := "Road user x has turned to the left since it entered region r: the signed heading change of x (degrees, left positive, integrated from its yaw rate kin.yaw_rate), counted from the latest observation at which x's footprint began to overlap r (rel.occupies: overlapping there and not at the observation before), exceeds the formal min_turn_angle; max_step is the longest interval between consecutive observations integrated as one sample. False where that heading change is at most min_turn_angle (x went straight, turned to the right, or has not yet turned so far); unknown where x has not entered r in the trace, where an unknown occupancy could hide the entry, where an interval since the observation before the entry exceeds max_step, or where a yaw rate since then is missing. A heading change beyond a right angle (a turn that reverses the direction) still holds. It reads x's own heading, so a road that bends to the left within r counts as a turn to the left. It does not require that x still overlaps r. Not denoted: a turn to the right, a lane change outside r, or x's leaving r."
    definition := none
    args := [("x", .track), ("r", .region)]
    params := [⟨"min_turn_angle", .degree⟩, ⟨"max_step", .second⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.turned_left_since_entering
