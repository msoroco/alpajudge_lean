/-
  drv.interaction.following — Road user x travels behind road user y in the same lane at an observation: y is ahead of x along the lane direction in a lane both occupy (rel.ahead_behind_in_lane), and their headings are aligned, the cosine of the angle between them above the formal direction_tolerance (rel.same_direction). It is false where y is not ahead of x in such a lane or the headings are not aligned, and unknown where a relation that could decide it is not observed. A state at one observation; it does not require y to be the nearest road user ahead of x, and it says nothing of the gap between them, which the caller bounds. Not denoted: a road user in an adjacent lane, an oncoming road user, or an overtaking.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    y is ahead of x along the lane direction in a lane both occupy: atoms ['rel.ahead_behind_in_lane'], concepts []
    their headings are aligned, the cosine of the angle between them above the formal direction_tolerance: atoms ['rel.same_direction'], concepts []

  Written as: `rel_ahead_behind_in_lane [y, x]` (the atom reads "first ahead of second", so y is
  first) ∧ `rel_same_direction [x, y] [direction_tolerance]`. No narrowing: the contract names both
  atoms and the tolerance's role exactly; "a lane both occupy" is the shared-lane condition the
  ahead/behind atom itself reads, so no lane quantifier is added.

  No magnitude below is this file's own: parameters are formals the caller fills.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.interaction.following

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"
def aY : Arg := .var "y"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pDirectionTolerance : Term := .param "direction_tolerance"

/-- y is ahead of x along the lane direction in a lane both occupy: `rel_ahead_behind_in_lane a b`
    reads "a ahead of b", so y fills `a` and x fills `b`. The shared lane and its direction are the
    atom's own (it is false where no lane is shared, unknown where a shared lane's direction is not
    observed). -/
def yAheadOfXInLane : Formula := .atom "rel_ahead_behind_in_lane" [aY, aX] []

/-- Their headings aligned: the cosine of the angle between them above `direction_tolerance`. -/
def headingsAligned : Formula := .atom "rel_same_direction" [aX, aY] [pDirectionTolerance]

/-- Both, at the one observation; three-valued conjunction gives false where either is false and
    unknown where neither is false and one is unobserved. -/
def body : Formula := .and yAheadOfXInLane headingsAligned

def concept : Concept :=
  { id := "drv.interaction.following"
    contract := "Road user x travels behind road user y in the same lane at an observation: y is ahead of x along the lane direction in a lane both occupy (rel.ahead_behind_in_lane), and their headings are aligned, the cosine of the angle between them above the formal direction_tolerance (rel.same_direction). It is false where y is not ahead of x in such a lane or the headings are not aligned, and unknown where a relation that could decide it is not observed. A state at one observation; it does not require y to be the nearest road user ahead of x, and it says nothing of the gap between them, which the caller bounds. Not denoted: a road user in an adjacent lane, an oncoming road user, or an overtaking."
    definition := none
    args := [("x", .track), ("y", .track)]
    params := [⟨"direction_tolerance", .ratio⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.interaction.following
