/-
  drv.interaction.overtaking — Road user x is overtaking road user y at an observation: both travel in the same direction, the cosine of the angle between their headings above the formal direction_tolerance (rel.same_direction); x's speed (kin.speed) exceeds y's by more than the formal speed_tolerance; x occupies a lane that y does not occupy (rel.occupies, st.lane); and y is not wholly behind x: the projections of their bodies on x's heading overlap (rel.longitudinal_overlap at least zero), or y lies ahead of x in x's frame (rel.bearing, longitudinal component positive). It is false where any of these fails, and unknown where a condition that could decide it is not observed. A state at one observation, holding from the moment x occupies a lane y does not until y is wholly behind x. Not denoted: following y in its lane (x then occupies no lane y does not), a lane change unrelated to y (no speed excess over y or y wholly behind x), or a completed pass.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Written as one conjunction at one observation, no time operator (the contract: "a state at one
  observation"):
    - same direction: `rel_same_direction x y [direction_tolerance]`;
    - speed excess: `kin_speed x − kin_speed y > speed_tolerance`;
    - own lane: `∃ l : lane, rel_occupies x l ∧ ¬ rel_occupies y l` (st.lane is the quantifier's kind);
    - not wholly behind: `rel_longitudinal_overlap x y ≥ 0 ∨ rel_bearing x y ahead` (the `ahead`
      accessor is the longitudinal component of y's bearing from x being positive).
  Three-valued conjunction/disjunction give "false where any of these fails, unknown where a
  condition that could decide it is not observed". No choice was left open: no narrowing.

  Elements (contract words → atoms, concepts):
    both travel in the same direction, the cosine of the angle between their headings above the formal direction_tolerance: atoms ['rel.same_direction'], concepts []
    x's speed (kin.speed) exceeds y's by more than the formal speed_tolerance: atoms ['kin.speed'], concepts []
    x occupies a lane that y does not occupy: atoms ['rel.occupies', 'st.lane'], concepts []
    y is not wholly behind x: the projections of their bodies on x's heading overlap (rel.longitudinal_overlap at least zero), or y lies ahead of x in x's frame (rel.bearing, longitudinal component positive): atoms ['rel.longitudinal_overlap', 'rel.bearing'], concepts []

  No magnitude below is this file's own: parameters are formals the caller fills.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.interaction.overtaking

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"
def aY : Arg := .var "y"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pDirectionTolerance : Term := .param "direction_tolerance"
def pSpeedTolerance : Term := .param "speed_tolerance"

/-- "both travel in the same direction, the cosine of the angle between their headings above the
    formal direction_tolerance": `rel_same_direction x y` with the tolerance passed as its parameter. -/
def sameDirection : Formula := .atom "rel_same_direction" [aX, aY] [pDirectionTolerance]

/-- "x's speed (kin.speed) exceeds y's by more than the formal speed_tolerance":
    speed(x) − speed(y) > speed_tolerance. -/
def fasterThan : Formula :=
  .cmp (.sub (.measure "kin_speed" [aX]) (.measure "kin_speed" [aY])) .gt pSpeedTolerance

/-- "x occupies a lane that y does not occupy": some region of kind `lane` (st.lane, the kind the
    quantifier ranges over) that x occupies and y does not; the bound lane is anchored to x and y
    through `rel_occupies`. -/
def ownLane : Formula :=
  .existsRegion (.lit "lane") "l"
    (.and (.atom "rel_occupies" [aX, .var "l"] [])
          (.not (.atom "rel_occupies" [aY, .var "l"] [])))

/-- "y is not wholly behind x: the projections of their bodies on x's heading overlap
    (rel.longitudinal_overlap at least zero), or y lies ahead of x in x's frame (rel.bearing,
    longitudinal component positive)". The bearing's `ahead` accessor is exactly the longitudinal
    component of y's bearing from x being positive. -/
def notWhollyBehind : Formula :=
  .or (.cmp (.measure "rel_longitudinal_overlap" [aX, aY]) .ge (.lit Q.zero .metre))
      (.atom "rel_bearing" [aX, aY, .lit "ahead"] [])

/-- The conjunction of the four conditions, at one observation. -/
def body : Formula :=
  .and sameDirection (.and fasterThan (.and ownLane notWhollyBehind))

def concept : Concept :=
  { id := "drv.interaction.overtaking"
    contract := "Road user x is overtaking road user y at an observation: both travel in the same direction, the cosine of the angle between their headings above the formal direction_tolerance (rel.same_direction); x's speed (kin.speed) exceeds y's by more than the formal speed_tolerance; x occupies a lane that y does not occupy (rel.occupies, st.lane); and y is not wholly behind x: the projections of their bodies on x's heading overlap (rel.longitudinal_overlap at least zero), or y lies ahead of x in x's frame (rel.bearing, longitudinal component positive). It is false where any of these fails, and unknown where a condition that could decide it is not observed. A state at one observation, holding from the moment x occupies a lane y does not until y is wholly behind x. Not denoted: following y in its lane (x then occupies no lane y does not), a lane change unrelated to y (no speed excess over y or y wholly behind x), or a completed pass."
    definition := none
    args := [("x", .track), ("y", .track)]
    params := [⟨"direction_tolerance", .ratio⟩, ⟨"speed_tolerance", .metrePerSecond⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.interaction.overtaking
