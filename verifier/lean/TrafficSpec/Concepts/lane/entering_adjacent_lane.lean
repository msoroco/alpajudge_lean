/-
  drv.lane.entering_adjacent_lane — Road user x begins to move from lane l into lane m, a neighbouring lane of l of the same direction, at an observation. It holds where m is the left or the right neighbour of l (st.lane_adjacency), x's footprint overlaps m here and did not overlap m at the observation before (rel.occupies on m became true here), x's footprint overlaps l here, x's footprint overlaps no intersection of the scene (rel.occupies, st.intersection), and x travels along l: the cosine of the angle between x's heading (kin.heading) and l's designated direction (st.lane_direction), both read normalised, exceeds the formal along_cosine. It holds only at the observation at which the overlap with m begins, not at later observations while x straddles the two lanes or occupies m. False where m is no neighbour of l, where x does not overlap m here or already overlapped it at the observation before, where x does not overlap l here, where x overlaps an intersection, or where the cosine is at most along_cosine; unknown where an adjacency, an occupancy, the heading or the direction that could decide it is not observed. Not denoted: a move into a lane ahead or behind on the same line (st.lane_connectivity) or across a junction; a move onto a shoulder, a bicycle lane or a lane of the opposite direction; a road user turning across or crossing the lanes, or passing through an intersection; the drift within l before x's footprint reaches m; a turn signal.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    m is the left or the right neighbour of l (st.lane_adjacency): atoms ['st.lane_adjacency'], concepts []
    x's footprint overlaps m here and did not overlap m at the observation before (rel.occupies on m became true here), x's footprint overlaps l here: atoms ['rel.occupies', 'st.lane'], concepts []
    x's footprint overlaps no intersection of the scene (rel.occupies, st.intersection): atoms ['rel.occupies', 'st.intersection'], concepts []
    the cosine of the angle between x's heading (kin.heading) and l's designated direction (st.lane_direction), both read normalised, exceeds the formal along_cosine: atoms ['kin.heading', 'st.lane_direction'], concepts []

  No magnitude below is this file's own: parameters are formals the caller fills.

  The writing:
    lanes           := st_lane(l) ∧ st_lane(m)                       ("lane l", "lane m")
    neighbour       := st_lane_adjacency(l, left, m) ∨ st_lane_adjacency(l, right, m)
    entersM         := rises(rel_occupies(x, m))                     (overlap with m begins here)
    onL             := rel_occupies(x, l)
    offIntersections:= ¬ ∃ i : intersection. rel_occupies(x, i)      (every intersection of the
                       scene; the quantifier's kind is st.intersection, and a region the source
                       cannot place in the kind makes it unknown)
    alongL          := d·|d| > c·|c|·(h·h)(e·e), with h the heading as read, e l's direction as
                       read, d = h·e, c = along_cosine.
  h = f·û and e = g·ê with f, g ≥ 1, so d = cos·f·g and (h·h)(e·e) = f²g²; t ↦ t·|t| is strictly
  increasing and f²g² > 0 cancels, so alongL is exactly cos > along_cosine for either sign of the
  parameter, with no square root, no division and no case split. Equality reads false, as the
  contract states ("at most along_cosine" is false). `rises` is false at the first observation of
  the trace (no observation before it to compare); the contract speaks of the observation before,
  so this is its reading, not a choice. The body carries no literal but the side spellings and the
  quantifier's kind. No narrowing.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.lane.entering_adjacent_lane

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"
def aL : Arg := .var "l"
def aM : Arg := .var "m"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pAlongCosine : Term := .param "along_cosine"

/-- "lane l", "lane m": both regions are lanes (st.lane). -/
def lanes : Formula := .and (.atom "st_lane" [aL] []) (.atom "st_lane" [aM] [])

/-- "m is the left or the right neighbour of l (st.lane_adjacency)". -/
def neighbour : Formula :=
  .or (.atom "st_lane_adjacency" [aL, .lit "left", aM] [])
      (.atom "st_lane_adjacency" [aL, .lit "right", aM] [])

/-- "x's footprint overlaps m here and did not overlap m at the observation before". -/
def entersM : Formula := .rises (.atom "rel_occupies" [aX, aM] [])

/-- "x's footprint overlaps l here". -/
def onL : Formula := .atom "rel_occupies" [aX, aL] []

/-- "x's footprint overlaps no intersection of the scene": every intersection of the scene (the
    quantifier's kind, st.intersection) is one x does not occupy. -/
def offIntersections : Formula :=
  .not (.existsRegion (.lit "intersection") "i" (.atom "rel_occupies" [aX, .var "i"] []))

/-- x's heading as read (kin.heading: the unit vector times a factor f ≥ 1). -/
def hdg (c : String) : Term := .measure "kin_heading" [aX, .lit c]

/-- l's designated direction as read (st.lane_direction: the unit vector times a factor g ≥ 1). -/
def dir (c : String) : Term := .measure "st_lane_direction" [aL, .lit c]

/-- d := heading · direction = cos · f · g. -/
def dotHD : Term := .add (.mul (hdg "x") (dir "x")) (.mul (hdg "y") (dir "y"))

/-- |heading|² · |direction|² = f² · g². -/
def normsSq : Term :=
  .mul (.add (.mul (hdg "x") (hdg "x")) (.mul (hdg "y") (hdg "y")))
       (.add (.mul (dir "x") (dir "x")) (.mul (dir "y") (dir "y")))

/-- "the cosine … exceeds the formal along_cosine": d·|d| > c·|c|·f²g². Since t ↦ t·|t| is
    strictly increasing and f²g² > 0 cancels, this is cos·|cos| > c·|c|, i.e. cos > c, for any
    sign of c; a cosine equal to along_cosine reads false. -/
def alongL : Formula :=
  .cmp (.mul dotHD (.abs dotHD)) .gt (.mul (.mul pAlongCosine (.abs pAlongCosine)) normsSq)

def body : Formula :=
  .and lanes (.and neighbour (.and entersM (.and onL (.and offIntersections alongL))))

def concept : Concept :=
  { id := "drv.lane.entering_adjacent_lane"
    contract := "Road user x begins to move from lane l into lane m, a neighbouring lane of l of the same direction, at an observation. It holds where m is the left or the right neighbour of l (st.lane_adjacency), x's footprint overlaps m here and did not overlap m at the observation before (rel.occupies on m became true here), x's footprint overlaps l here, x's footprint overlaps no intersection of the scene (rel.occupies, st.intersection), and x travels along l: the cosine of the angle between x's heading (kin.heading) and l's designated direction (st.lane_direction), both read normalised, exceeds the formal along_cosine. It holds only at the observation at which the overlap with m begins, not at later observations while x straddles the two lanes or occupies m. False where m is no neighbour of l, where x does not overlap m here or already overlapped it at the observation before, where x does not overlap l here, where x overlaps an intersection, or where the cosine is at most along_cosine; unknown where an adjacency, an occupancy, the heading or the direction that could decide it is not observed. Not denoted: a move into a lane ahead or behind on the same line (st.lane_connectivity) or across a junction; a move onto a shoulder, a bicycle lane or a lane of the opposite direction; a road user turning across or crossing the lanes, or passing through an intersection; the drift within l before x's footprint reaches m; a turn signal."
    definition := none
    args := [("x", .track), ("l", .region), ("m", .region)]
    params := [⟨"along_cosine", .ratio⟩]
    body := .formula body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.lane.entering_adjacent_lane
