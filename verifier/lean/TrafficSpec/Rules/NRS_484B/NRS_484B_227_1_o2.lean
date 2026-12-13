/-
  NRS_484B_227_1_o2 — NRS-484B-227-1

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    f0 (boilerplate): 1.
    f1 (subject): Every vehicle
    f2 (trigger): driven upon a divided highway
    f3 (sibling): must be driven only upon the right-hand roadway
    f4 (obligation): and must not be driven over, across or within any dividing space, barrier or section
    f5 (sibling): or make any left turn, semicircular turn or U-turn
    f6 (exception): except through an opening in the barrier or dividing section or space or at a crossover or intersection established by a public authority

  Elements (span → atoms, derived):
    f1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    f2: atoms ['st.highway', 'st.median_or_divider', 'st.on_way', 'st.roadway', 'rel.occupies'], derived []
    f4: atoms ['st.median_or_divider', 'rel.occupies'], derived []
    f6: atoms ['st.median_or_divider', 'st.intersection', 'rel.occupies'], derived []

  How each span is written:
    f1: `ru_aggregate x "DEF-NRS-484A-320::vehicle"`.
    f2: `dividedHighwayUnder h`: h is a `highway` region on which some `median_or_divider` region
        lies (`st_on_way d h`), and x's footprint overlaps (`rel_occupies`) a `roadway` or a
        `median_or_divider` region lying on h. The applicability asks for some such h.
    f4: for every highway h so selected, x's footprint overlaps no `median_or_divider` region lying
        on h. The selection is written again (rule 3c) without its roadway limb: wherever the
        conclusion is at stake x overlaps a median on h, so the median limb holds and the roadway
        limb is redundant there (the gate found it vacuous); the denotation is unchanged.
    f6 (lifts_duty, negated in the applicability, as the record's applicability states it): x's
        footprint overlaps an `intersection`, or a `median_or_divider` region whose `opening`
        attribute is set (`st_median_or_divider_opening`). The record's applicability states this
        exception of x's position as a whole (not of the medians on h), so it stays in the
        applicability alone.
  Choices: the obligation is stated for every selected highway (the duty at each selected region);
  no other choice was left open.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_227_1_o2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

def zeroMetres : Term := .lit Q.zero .metre

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- f2: the highway `h` is divided (a median or divider lies on it) and x is upon it (x's footprint
    overlaps a roadway or a median or divider lying on it). -/
def dividedHighwayUnder (h : String) : Formula :=
  .and
    (.existsRegion (.lit "median_or_divider") "d"
      (.atom "st_on_way" [.var "d", .var h] []))
    (.or
      (.existsRegion (.lit "roadway") "r"
        (.and (.atom "st_on_way" [.var "r", .var h] [])
              (.atom "rel_occupies" [vX, .var "r"] [])))
      (.existsRegion (.lit "median_or_divider") "u"
        (.and (.atom "st_on_way" [.var "u", .var h] [])
              (.atom "rel_occupies" [vX, .var "u"] []))))

/-- f6: x is at an intersection, or within a median or divider carrying the opening attribute. -/
def exceptionF6 : Formula :=
  .or
    (.existsRegion (.lit "intersection") "i"
      (.atom "rel_occupies" [vX, .var "i"] []))
    (.existsRegion (.lit "median_or_divider") "o"
      (.and (.atom "rel_occupies" [vX, .var "o"] [])
            (.atom "st_median_or_divider_opening" [.var "o"] [])))

/-- Applicability: f2 (trigger): driven upon a divided highway; f6 (exception, lifts_duty: negated): except through an opening in the barrier or dividing section or space or at a crossover or intersection established by a public authority -/
def applicability : Formula :=
  .and
    (.existsRegion (.lit "highway") "h" (dividedHighwayUnder "h"))
    (.not exceptionF6)

/-- The selection of `h` as the obligation re-reads it: `h` is divided and x is upon it. Of f2's two
    ways of being upon `h`, only the median limb can ever be at stake here: wherever x's footprint
    overlaps a median lying on `h` (the only case the conclusion below can fail or be unknown), the
    median limb holds of that median, so the roadway limb decides nothing in the obligation and is
    left out of it (the gate's adequacy check holds it vacuous there). -/
def dividedHighwayUnderOnMedian (h : String) : Formula :=
  .and
    (.existsRegion (.lit "median_or_divider") "d"
      (.atom "st_on_way" [.var "d", .var h] []))
    (.existsRegion (.lit "median_or_divider") "u"
      (.and (.atom "st_on_way" [.var "u", .var h] [])
            (.atom "rel_occupies" [vX, .var "u"] [])))

/-- Obligation: f4 (obligation): and must not be driven over, across or within any dividing space, barrier or section -/
def obligation : Formula :=
  .forallRegion (.lit "highway") "h"
    (.implies (dividedHighwayUnderOnMedian "h")
      (.forallRegion (.lit "median_or_divider") "m"
        (.implies (.atom "st_on_way" [.var "m", .var "h"] [])
          (.not (.atom "rel_occupies" [vX, .var "m"] [])))))

def rule : Rule :=
  { id := "NRS_484B_227_1_o2"
    laws := ["NRS-484B-227-1"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := []
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_227_1_o2
