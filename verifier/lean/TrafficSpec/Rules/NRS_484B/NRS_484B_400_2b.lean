/-
  NRS_484B_400_2b — NRS-484B-400-2b

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (subject): If the driver of a vehicle
    s2 (trigger): intends to turn
    s3 (trigger): at an intersection
    s4 (boilerplate): and: 2.
    s5 (condition): Both intersecting highways are two-directional:
    s6 (condition): (b) After entering the intersection,
    s7 (condition): the left turn
    s8 (obligation): must be made so as to leave the intersection to the right of the centerline
    s9 (condition): of the highway being entered;
    s10 (boilerplate): and

  Elements (span → atoms, derived):
    s1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s3: atoms ['rel.occupies', 'st.intersection'], derived []
    s5: atoms ['st.highway', 'st.intersection', 'st.lane_direction', 'st.median_or_divider', 'st.on_way', 'st.travel_region'], derived []
    s6: atoms ['rel.occupies', 'st.intersection'], derived []
    s7: atoms [], derived ['drv.motion.turned_left_since_entering']
    s8: atoms ['prim.region_lateral_offset', 'st.centre_line', 'rel.occupies', 'st.intersection'], derived []
    s9: atoms ['st.highway', 'st.on_way', 'rel.occupies', 'st.lane', 'st.roadway'], derived []

  How each span is written:
    s1: `ru_aggregate x "DEF-NRS-484A-320::vehicle"`, the binder's class; the driver is read through
        the vehicle's controlled motion (the record's observable reading), so nothing else is said.
    s3/s6/s8 (leaving): an intersection `i` (quantifier of kind `intersection`) that x leaves here:
        `rises (not (rel_occupies x i))` — x's footprint overlapped i at the observation before and
        does not overlap it here. The entry ("after entering") is the start from which the turn is
        read (inside the concept) and from which the intention is searched (below).
    s5: every highway `hb` on which i lies (`forallRegion highway`, `st_on_way i hb`) is
        two-directional: no median_or_divider lies on it (`st_on_way md hb` for no `md`), and two
        travel regions `ta`, `tb` lying on it have designated directions whose cosine — the dot
        product of the two normalised `st_lane_direction` vectors, components "x" and "y" — is below
        `-p.opposite_direction_tolerance`.
    s2: the declared intention `int.turn_left x i`, read with `since` over the stay in i: at some
        observation at which x overlapped i, the intention was declared, and from it to here x
        overlapped i at every observation except here, where it leaves (the `since` operand is
        `rel_occupies x i ∨ leaves`, true here only because x leaves, so the search cannot reach
        back past x's latest entry). Only declarations at or before the judged observation are read.
    s7: `drv_motion_turned_left_since_entering(x, i; p.turn_heading_change_min,
        p.heading_since_step_carla_scene_graph)` at this observation.
    s9: the highway being entered is every highway `he` on which i lies and on which a lane or a
        roadway lies that x's footprint overlaps here (`st_on_way l he ∧ rel_occupies x l`, for a
        region `l` of kind `lane`, or `rw` of kind `roadway`).
    s8 (duty): every centre line `c` lying on `he` lies to x's left here:
        `prim_region_lateral_offset(x, c) > 0`. Guarded by `definedWhen` on the existence of a centre
        line on `he`, so a highway with no centre line recorded leaves the duty unknown, never
        compliant by an empty quantifier.
    The obligation re-binds `i` with the applicability's whole selection (`selection`), so the
    intersection it speaks of is the one the applicability selected.

  Choices the record did not dictate: none beyond the forms above (the cosine as the dot product of
  the two normalised direction vectors; the stay in i written with `since` as described).

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_400_2b

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pHeadingSinceStepCarlaSceneGraph : Term := .param "p.heading_since_step_carla_scene_graph"
def pOppositeDirectionTolerance : Term := .param "p.opposite_direction_tolerance"
def pTurnHeadingChangeMin : Term := .param "p.turn_heading_change_min"

def zeroMetres : Term := .lit Q.zero .metre

/-- x's footprint overlaps region `r` (rel.occupies). -/
def occ (r : String) : Formula := .atom "rel_occupies" [vX, .var r] []

/-- Region `r` lies on way `w` (st.on_way). -/
def onWay (r w : String) : Formula := .atom "st_on_way" [.var r, .var w] []

/-- s3/s6/s8: x leaves region `i` here: overlapping at the observation before, not here. -/
def leaves (i : String) : Formula := .rises (.not (occ i))

/-- The cosine of the designated directions of carriers `a` and `b` (st.lane_direction, read
    normalised): the dot product of the two direction vectors. -/
def dirCos (a b : String) : Term :=
  .add (.mul (.measure "st_lane_direction" [.var a, .lit "x"]) (.measure "st_lane_direction" [.var b, .lit "x"]))
       (.mul (.measure "st_lane_direction" [.var a, .lit "y"]) (.measure "st_lane_direction" [.var b, .lit "y"]))

/-- s5: highway `h` is two-directional: undivided (no median_or_divider lies on it) and two travel
    regions lying on it have opposed designated directions. -/
def twoDirectional (h : String) : Formula :=
  .and (.not (.existsRegion (.lit "median_or_divider") "md" (onWay "md" h)))
       (.existsRegion (.lit "travel_region") "ta"
         (.existsRegion (.lit "travel_region") "tb"
           (.and (onWay "ta" h)
             (.and (onWay "tb" h)
               (.cmp (dirCos "ta" "tb") .lt (.neg pOppositeDirectionTolerance))))))

/-- s5: both (every) intersecting highways, those intersection `i` lies on, are two-directional. -/
def bothTwoDirectional (i : String) : Formula :=
  .forallRegion (.lit "highway") "hb" (.implies (onWay i "hb") (twoDirectional "hb"))

/-- s2: during x's stay in `i`, ending here as x leaves, the source declared that x intends a left
    turn at `i`. -/
def intendedDuringStay (i : String) : Formula :=
  .since (.or (occ i) (leaves i)) (.and (occ i) (.intent "int.turn_left" vX (.var i)))

/-- s7: x has turned left since it entered `i`. -/
def turnedLeft (i : String) : Formula :=
  .derived "drv_motion_turned_left_since_entering" [vX, .var i]
    [pTurnHeadingChangeMin, pHeadingSinceStepCarlaSceneGraph]

/-- The whole selection of the intersection `i`: x leaves it here, every highway it lies on is
    two-directional, the left-turn intention was declared during the stay, x turned left since
    entering it. -/
def selection (i : String) : Formula :=
  .and (leaves i)
    (.and (bothTwoDirectional i)
      (.and (intendedDuringStay i) (turnedLeft i)))

/-- s9: highway `h` is the highway being entered: a lane or a roadway lying on it that x's footprint
    overlaps here. -/
def entered (h : String) : Formula :=
  .or (.existsRegion (.lit "lane") "l" (.and (onWay "l" h) (occ "l")))
      (.existsRegion (.lit "roadway") "rw" (.and (onWay "rw" h) (occ "rw")))

/-- s8: every centre line lying on highway `h` lies to x's left here; unknown where none is recorded. -/
def rightOfCentreLine (h : String) : Formula :=
  .definedWhen (.existsRegion (.lit "centre_line") "c" (onWay "c" h))
    (.forallRegion (.lit "centre_line") "c"
      (.implies (onWay "c" h)
        (.cmp (.quantity "prim_region_lateral_offset" [vX, .var "c"] []) .gt zeroMetres)))

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- Applicability: s2 (trigger): intends to turn; s3 (trigger): at an intersection; s5 (condition): Both intersecting highways are two-directional:; s6 (condition): (b) After entering the intersection,; s7 (condition): the left turn; s9 (condition): of the highway being entered; -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i" (selection "i")

/-- Obligation: s8 (obligation): must be made so as to leave the intersection to the right of the centerline -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.implies (selection "i")
      (.forallRegion (.lit "highway") "he"
        (.implies (.and (onWay "i" "he") (entered "he"))
          (rightOfCentreLine "he"))))

def rule : Rule :=
  { id := "NRS_484B_400_2b"
    laws := ["NRS-484B-400-2b"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := ["int.turn_left"]
    facts := []
    operationalizations := []
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_400_2b
