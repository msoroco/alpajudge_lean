/-
  NRS_484B_400_2a — NRS-484B-400-2a

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    j1 (subject): If the driver of a vehicle
    j2 (trigger): intends to turn
    j3 (trigger): at an intersection
    j4 (boilerplate): and:
    j5 (boilerplate): 2.
    j6 (condition): Both intersecting highways are two-directional:
    j7 (boilerplate): (a)
    j8 (condition): The approach for a left turn
    j9 (obligation): must be made in that portion of the right half of the highway nearest the centerline thereof;

  Elements (span → atoms, derived):
    j1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    j3: atoms ['st.intersection', 'rel.occupies', 'st.lane_enters', 'st.travel_region'], derived []
    j6: atoms ['st.highway', 'st.on_way', 'st.intersection', 'st.median_or_divider', 'st.lane_direction', 'st.travel_region'], derived []
    j8: atoms ['rel.occupies', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived []
    j9: atoms ['st.lane', 'st.lane_adjacency', 'st.centre_turn_lane', 'rel.occupies'], derived []

  How each span is written.
    j1  `ru_aggregate x "DEF-NRS-484A-320::vehicle"` (the binder's class).
    j3  an intersection `i` (quantifier over kind `intersection`) that x enters at the judged
        observation: `rises (rel_occupies x i)`.
    j8  the approach: some carrier `c` (quantifier over kind `travel_region`, `c` not `i` itself)
        with `st_lane_enters c i` that x occupies here or at the observation before. "Here or at
        the observation before" is `occ ∨ rises (¬ occ)`: `rises (¬ occ)` is "not here, and at the
        previous observation".
    j2  `intent int.turn_left x i`, read at the judged observation.
    j6  every highway `h` with `st_on_way i h` is two-directional: no region of kind
        `median_or_divider` lies on it (`st_on_way d h`), and two carriers `a`, `b` of kind
        `travel_region` on it have normalised `st_lane_direction` whose dot product
        (`ax·bx + ay·by`) is below `−p.opposite_direction_tolerance`.
    j9  the obligation repeats the whole selection of `i` (j3, j8, j2, j6; rule 3c), then requires
        every carrier `c ≠ i` with `st_lane_enters c i` that x occupies here to be either a region
        of kind `lane` of ordinal 1 or of kind `centre_turn_lane` (`same` ties the kind quantifier
        to `c`). Ordinal 1 is written through the same atom's left-neighbour reading
        (`st_lane_adjacency c "left" l2`): Core's `st_lane_left_of` is decided false for every
        `l2` exactly where the lane is first from the left (ordinal 1) and true for the recorded
        left neighbour otherwise, so "no lane is c's left neighbour" is ordinal 1 without a
        numeric literal; it is unknown where neither the neighbour nor the ordinal is observed.
        A shoulder or a bicycle lane entering `i` that x occupies is of neither kind: violated.

  Choices the record did not dictate:
    * `c ≠ i` (`.not (.same c i)`): the intersection is itself of kind `travel_region` but is no
      approach carrier of itself; without it `st_lane_enters i i`, unrecorded on an intersection,
      would leave every verdict unknown. This states nothing narrower than the record.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_400_2a

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pOppositeDirectionTolerance : Term := .param "p.opposite_direction_tolerance"

def zeroMetres : Term := .lit Q.zero .metre

def vI : Arg := .var "i"
def vC : Arg := .var "c"
def vH : Arg := .var "h"

/-- x occupies region `r`. -/
def occ (r : Arg) : Formula := .atom "rel_occupies" [vX, r] []

/-- Carrier `c` is an approach to intersection `i` (its entrance end is `i`). -/
def entersAt (c i : Arg) : Formula := .atom "st_lane_enters" [c, i] []

/-- Region `r` lies on highway `h`. -/
def onWay (r h : Arg) : Formula := .atom "st_on_way" [r, h] []

/-- A component of a carrier's normalised designated direction. -/
def dir (r : Arg) (k : String) : Term := .measure "st_lane_direction" [r, .lit k]

/-- j8: x occupies, here or at the observation before, a carrier `c` entering `i`. -/
def approachThrough : Formula :=
  .existsRegion (.lit "travel_region") "c"
    (.and (.not (.same vC vI))
      (.and (entersAt vC vI)
        (.or (occ vC) (.rises (.not (occ vC))))))

/-- j6: highway `h` is two-directional — undivided, carrying two carriers of opposite direction. -/
def twoDirectional : Formula :=
  .and
    (.not (.existsRegion (.lit "median_or_divider") "d" (onWay (.var "d") vH)))
    (.existsRegion (.lit "travel_region") "a"
      (.existsRegion (.lit "travel_region") "b"
        (.and (onWay (.var "a") vH)
          (.and (onWay (.var "b") vH)
            (.cmp
              (.add (.mul (dir (.var "a") "x") (dir (.var "b") "x"))
                    (.mul (dir (.var "a") "y") (dir (.var "b") "y")))
              .lt
              (.neg pOppositeDirectionTolerance))))))

/-- j6: both (every) highways meeting at `i` are two-directional. -/
def bothTwoDirectional : Formula :=
  .forallRegion (.lit "highway") "h" (.implies (onWay vI vH) twoDirectional)

/-- The record's whole selection of the intersection `i` (j3, j2, j8, j6). -/
def selected : Formula :=
  .and (.rises (occ vI))
    (.and (.intent "int.turn_left" vX vI)
      (.and approachThrough bothTwoDirectional))

/-- j9: carrier `c` is the portion nearest the centerline: a lane of ordinal 1 (no lane is its
    left neighbour of the same direction), or a centre turn lane. -/
def nearestCentreline : Formula :=
  .or
    (.existsRegion (.lit "lane") "l"
      (.and (.same (.var "l") vC)
        (.not (.existsRegion (.lit "lane") "l2"
          (.atom "st_lane_adjacency" [.var "l", .lit "left", .var "l2"] [])))))
    (.existsRegion (.lit "centre_turn_lane") "k" (.same (.var "k") vC))

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- Applicability: j2 (trigger): intends to turn; j3 (trigger): at an intersection; j6 (condition): Both intersecting highways are two-directional:; j8 (condition): The approach for a left turn -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i" selected

/-- Obligation: j9 (obligation): must be made in that portion of the right half of the highway nearest the centerline thereof; -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.implies selected
      (.forallRegion (.lit "travel_region") "c"
        (.implies (.and (.not (.same vC vI)) (.and (entersAt vC vI) (occ vC)))
          nearestCentreline)))

def rule : Rule :=
  { id := "NRS_484B_400_2a"
    laws := ["NRS-484B-400-2a"]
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
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_400_2a
