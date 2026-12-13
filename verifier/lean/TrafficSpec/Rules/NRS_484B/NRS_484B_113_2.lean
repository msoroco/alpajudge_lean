/-
  NRS_484B_113_2 — NRS-484B-113-2

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    g0 (subject): The driver of a vehicle:
    g1 (boilerplate): 2.
    g2 (obligation): Shall not back
    g3 (condition): into an intersection
    g4 (condition): on or over a crosswalk
    g5 (condition): or around a
    g6 (condition): street
    g7 (condition): corner
    g8 (boilerplate): and

  Elements (span → atoms, derived):
    g0: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    g2: atoms [], derived ['drv.motion.backing']
    g3: atoms ['st.intersection', 'rel.occupies'], derived []
    g4: atoms ['st.crosswalk', 'rel.occupies'], derived []
    g5: atoms [], derived ['drv.motion.turning']
    g7: atoms ['st.intersection', 'rel.occupies'], derived []

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_113_2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pSpeedResolution : Term := .param "p.speed_resolution"
def pYawRateResolution : Term := .param "p.yaw_rate_resolution"

def zeroMetres : Term := .lit Q.zero .metre

/-
  How each span is written.
    g0: the class of x is `ru_aggregate x "DEF-NRS-484A-320::vehicle"`; the driver is read through
        the vehicle's controlled motion (the record's own observable reading, not restated).
    g2: 'back' is `drv_motion_backing x` with p.speed_resolution.
    g3: situation (a), 'into an intersection': for some region i of kind `intersection`,
        `rises (rel_occupies x i)` — x's footprint overlaps i here and did not at the observation
        before.
    g4: situation (b), 'on or over a crosswalk': for some region c of kind `crosswalk`,
        `rel_occupies x c`.
    g5/g6/g7: situation (c), 'around a street corner': `asm.inside_city_limits` (g6, 'street')
        and, for some region j of kind `intersection`, `rel_occupies x j` (g7, 'corner'); the
        duty there is not backing while turning (g5, `drv_motion_turning x` with
        p.yaw_rate_resolution).
  Applicability: (a) ∨ (b) ∨ (c). Obligation: each situation, its region selection written again
  in full (rule 3c), implies its duty: (a) → ¬backing, (b) → ¬backing, (c) → ¬(backing ∧ turning).
  No choice beyond the record's was made; no narrowing is declared.
-/

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- g3: x enters an intersection here (its footprint overlaps it here and not at the observation before). -/
def entersIntersection : Formula :=
  .existsRegion (.lit "intersection") "i" (.rises (.atom "rel_occupies" [vX, .var "i"] []))

/-- g4: x's footprint overlaps a crosswalk. -/
def onCrosswalk : Formula :=
  .existsRegion (.lit "crosswalk") "c" (.atom "rel_occupies" [vX, .var "c"] [])

/-- g6/g7: inside city limits (a street), x's footprint overlaps an intersection (the corner). -/
def atStreetCorner : Formula :=
  .and (.asm "asm.inside_city_limits")
    (.existsRegion (.lit "intersection") "j" (.atom "rel_occupies" [vX, .var "j"] []))

/-- g2: x backs. -/
def backing : Formula := .derived "drv_motion_backing" [vX] [pSpeedResolution]

/-- g5: x's heading is changing. -/
def turning : Formula := .derived "drv_motion_turning" [vX] [pYawRateResolution]

/-- Applicability: g3 (condition): into an intersection; g4 (condition): on or over a crosswalk; g5 (condition): or around a; g6 (condition): street; g7 (condition): corner -/
def applicability : Formula :=
  .or entersIntersection (.or onCrosswalk atStreetCorner)

/-- Obligation: g2 (obligation): Shall not back -/
def obligation : Formula :=
  .and (.implies entersIntersection (.not backing))
    (.and (.implies onCrosswalk (.not backing))
      (.implies atStreetCorner (.not (.and backing turning))))

def rule : Rule :=
  { id := "NRS_484B_113_2"
    laws := ["NRS-484B-113-2"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := ["asm.inside_city_limits"]
    intentions := []
    facts := []
    operationalizations := []
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_113_2
