/-
  NRS_484B_227_1_o1 — NRS-484B-227-1

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    f0 (boilerplate): 1.
    f1 (subject): Every vehicle
    f2 (trigger): driven upon a divided highway
    f3 (obligation): must be driven only upon the right-hand roadway
    f4 (sibling): and must not be driven over, across or within any dividing space, barrier or section
    f5 (sibling): or make any left turn, semicircular turn or U-turn
    f6 (exception): except through an opening in the barrier or dividing section or space or at a crossover or intersection established by a public authority

  Elements (span → atoms, derived):
    f1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    f2: atoms ['st.highway', 'st.median_or_divider', 'st.on_way', 'st.roadway', 'rel.occupies'], derived []
    f3: atoms ['st.roadway', 'rel.occupies'], derived ['drv.motion.speed_along_carrier']
    f6: atoms ['st.median_or_divider', 'st.intersection', 'rel.occupies'], derived []

  How each span is written:
    f1: `ru_aggregate x "DEF-NRS-484A-320::vehicle"`.
    f2: some roadway r that x's footprint overlaps (`rel_occupies x r`) lies on a highway h
        (`st_on_way r h`, r the structure, h the way) on which some median_or_divider region m lies
        (`st_on_way m h`). Quantifier kinds `roadway`, `highway`, `median_or_divider` carry the
        kind atoms; m is anchored through h and r to x.
    f6 (lifts_duty): negated in the applicability. It speaks of where x is (an opening or an
        intersection), not of the selected roadway, so it stays in the applicability alone (rule 3c):
        not (x overlaps an intersection) and not (x overlaps a median_or_divider region with the
        opening attribute, `st_median_or_divider_opening`).
    f3: for every roadway r selected as in f2 (x overlaps it, it lies on a highway on which a
        median_or_divider lies — the whole selection restated), the signed speed of x along r
        (`drv_motion_speed_along_carrier x r`) is at least minus `p.speed_resolution`.

  No choice beyond the record's was made; no narrowing is declared.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_227_1_o1

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pSpeedResolution : Term := .param "p.speed_resolution"

def zeroMetres : Term := .lit Q.zero .metre

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- f2: roadway `r` lies on a highway on which a median_or_divider region lies (a divided highway). -/
def onDividedHighway (r : String) : Formula :=
  .existsRegion (.lit "highway") "h"
    (.and (.atom "st_on_way" [.var r, .var "h"] [])
      (.existsRegion (.lit "median_or_divider") "m"
        (.atom "st_on_way" [.var "m", .var "h"] [])))

/-- f2: x's footprint overlaps roadway `r` of a divided highway. -/
def uponDividedRoadway (r : String) : Formula :=
  .and (.atom "rel_occupies" [vX, .var r] []) (onDividedHighway r)

/-- f2 (trigger): driven upon a divided highway. -/
def trigger : Formula :=
  .existsRegion (.lit "roadway") "r" (uponDividedRoadway "r")

/-- f6 (exception): through an opening in the barrier or dividing section, or at an intersection. -/
def exception : Formula :=
  .or
    (.existsRegion (.lit "median_or_divider") "o"
      (.and (.atom "rel_occupies" [vX, .var "o"] [])
        (.atom "st_median_or_divider_opening" [.var "o"] [])))
    (.existsRegion (.lit "intersection") "i"
      (.atom "rel_occupies" [vX, .var "i"] []))

/-- Applicability: f2 (trigger): driven upon a divided highway; f6 (exception, lifts_duty: negated): except through an opening in the barrier or dividing section or space or at a crossover or intersection established by a public authority -/
def applicability : Formula := .and trigger (.not exception)

/-- Obligation: f3 (obligation): must be driven only upon the right-hand roadway -/
def obligation : Formula :=
  .forallRegion (.lit "roadway") "r"
    (.implies (uponDividedRoadway "r")
      (.cmp (.quantity "drv_motion_speed_along_carrier" [vX, .var "r"] [])
        .ge (.neg pSpeedResolution)))

def rule : Rule :=
  { id := "NRS_484B_227_1_o1"
    laws := ["NRS-484B-227-1"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_227_1_o1
