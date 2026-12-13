/-
  NRS_484B_227_1_o3 — NRS-484B-227-1

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    a0 (boilerplate): 1.
    a1 (subject): Every vehicle
    a2 (trigger): driven upon a divided highway
    a3 (sibling): must be driven only upon the right-hand roadway
    a4 (sibling): and must not be driven over, across or within any dividing space, barrier or section
    a5 (obligation): or make any left turn, semicircular turn or U-turn
    a6 (exception): except through an opening in the barrier or dividing section or space or at a crossover or intersection established by a public authority

  Elements (span → atoms, derived):
    a1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    a2: atoms ['rel.occupies', 'st.highway', 'st.median_or_divider', 'st.on_way', 'st.roadway'], derived []
    a5: atoms ['rel.occupies', 'st.roadway', 'kin.yaw_rate', 'kin.heading', 'st.lane_direction'], derived ['drv.motion.yawing_left', 'drv.motion.heading_across_carrier', 'drv.motion.heading_against_carrier', 'drv.motion.turning_to_reverse']
    a6: atoms ['rel.occupies', 'st.intersection', 'st.median_or_divider', 'st.on_way', 'kin.time'], derived []

  How each span is written:
    a1: `ru_aggregate x "DEF-NRS-484A-320::vehicle"`, the aggregate claimed whole.
    a2: some highway region h that x's footprint overlaps (rel_occupies), on which (st_on_way) lie
        a median_or_divider region and two roadway regions that are not the same region (`same`
        negated): the divided highway. kin.heading / yaw enter only through the a5 concepts.
    a5: for every highway h of the applicability's whole selection (written again in the
        obligation, rule 3c), x makes no turn:
          left turn — for every roadway r on h that x's footprint overlaps, not
            (yawing_left(x; p.yaw_rate_resolution) ∧ heading_across_carrier(x, r) > 0 ∧
             heading_against_carrier(x, r; reverse_cosine = −p.turn_heading_cos));
          semicircular turn or U-turn — not turning_to_reverse(x; p.yaw_rate_resolution,
            p.reversal_heading_cos, p.reversal_turn_window).
        The zero the across-component is compared with is the ratio zero (the quantity's unit 1).
    a6: meets_duty, beside the duty (`.or`): x's footprint overlaps an intersection lying on h, or a
        median_or_divider region lying on h whose opening attribute holds, at some observation
        within p.turn_place_window behind (onceWithin, time) or ahead (within, time) of the
        judged observation; the windows are read on kin.time.

  No choice beyond the record's was needed: no narrowing of this session's own.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_227_1_o3

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pReversalHeadingCos : Term := .param "p.reversal_heading_cos"
def pReversalTurnWindow : Term := .param "p.reversal_turn_window"
def pTurnHeadingCos : Term := .param "p.turn_heading_cos"
def pTurnPlaceWindow : Term := .param "p.turn_place_window"
def pYawRateResolution : Term := .param "p.yaw_rate_resolution"

def zeroMetres : Term := .lit Q.zero .metre
/-- Zero of the across-component (unit 1). -/
def zeroRatio : Term := .lit Q.zero .ratio

def vH : Arg := .var "h"

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- The highway `h` is divided: a median_or_divider and two distinct roadways lie on it. -/
def dividedOnH : Formula :=
  .and
    (.existsRegion (.lit "median_or_divider") "m" (.atom "st_on_way" [.var "m", vH] []))
    (.existsRegion (.lit "roadway") "r1"
      (.and (.atom "st_on_way" [.var "r1", vH] [])
        (.existsRegion (.lit "roadway") "r2"
          (.and (.atom "st_on_way" [.var "r2", vH] [])
            (.not (.same (.var "r1") (.var "r2")))))))

/-- The whole selection of `h`: x's footprint overlaps the highway h, and h is divided. -/
def selectionH : Formula :=
  .and (.atom "rel_occupies" [vX, vH] []) dividedOnH

/-- Applicability: a2 (trigger): driven upon a divided highway -/
def applicability : Formula :=
  .existsRegion (.lit "highway") "h" selectionH

/-- a5, left turn: x yaws left with its heading departed to the left of a roadway r on h that it
    overlaps, beyond the turn threshold. -/
def leftTurnOnH : Formula :=
  .existsRegion (.lit "roadway") "r"
    (.and (.and (.atom "st_on_way" [.var "r", vH] []) (.atom "rel_occupies" [vX, .var "r"] []))
      (.and (.derived "drv_motion_yawing_left" [vX] [pYawRateResolution])
        (.and (.cmp (.quantity "drv_motion_heading_across_carrier" [vX, .var "r"] []) .gt zeroRatio)
          (.derived "drv_motion_heading_against_carrier" [vX, .var "r"] [.neg pTurnHeadingCos]))))

/-- a5, semicircular turn or U-turn. -/
def uTurn : Formula :=
  .derived "drv_motion_turning_to_reverse" [vX]
    [pYawRateResolution, pReversalHeadingCos, pReversalTurnWindow]

/-- a5: x makes no left turn, semicircular turn or U-turn upon h. -/
def noTurnOnH : Formula :=
  .and (.not leftTurnOnH) (.not uTurn)

/-- a6, at one observation: x's footprint overlaps an intersection on h, or a median on h with an
    opening (crossover). -/
def atOpeningOnH : Formula :=
  .or
    (.existsRegion (.lit "intersection") "i"
      (.and (.atom "st_on_way" [.var "i", vH] []) (.atom "rel_occupies" [vX, .var "i"] [])))
    (.existsRegion (.lit "median_or_divider") "o"
      (.and (.and (.atom "st_on_way" [.var "o", vH] []) (.atom "rel_occupies" [vX, .var "o"] []))
        (.atom "st_median_or_divider_opening" [.var "o"] [])))

/-- a6: within p.turn_place_window behind or ahead of the judged observation. -/
def exceptionOnH : Formula :=
  .or (.onceWithin .time pTurnPlaceWindow "x" atOpeningOnH)
      (.within .time pTurnPlaceWindow "x" atOpeningOnH)

/-- Obligation: a5 (obligation): or make any left turn, semicircular turn or U-turn; a6 (exception, meets_duty: beside the duty): except through an opening in the barrier or dividing section or space or at a crossover or intersection established by a public authority -/
def obligation : Formula :=
  .forallRegion (.lit "highway") "h"
    (.implies selectionH (.or noTurnOnH exceptionOnH))

def rule : Rule :=
  { id := "NRS_484B_227_1_o3"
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
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_227_1_o3
