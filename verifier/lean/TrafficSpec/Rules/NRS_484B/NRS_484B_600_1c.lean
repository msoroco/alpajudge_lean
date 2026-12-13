/-
  NRS_484B_600_1c — NRS-484B-600-1c

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (subject): 1. It is unlawful for any person to drive or operate a vehicle of any kind or character
    s2 (boilerplate): at:
    s3 (obligation): (c) A rate of speed greater than that posted
    s4 (condition): by a public authority
    s5 (condition): for the particular portion of highway being traversed.

  Elements (span → atoms, derived):
    s1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s3: atoms ['kin.speed', 'dev.speed_limit_sign', 'dev.speed_limit_beacon'], derived []
    s4: atoms ['dev.speed_limit_sign'], derived []
    s5: atoms ['dev.governs', 'rel.occupies', 'st.travel_region', 'st.highway', 'st.on_way'], derived []

  How each span is written:
    s1: the class of x is `ru_aggregate x "DEF-NRS-484A-320::vehicle"`; 'drive or operate' is the
        record's observable reading (agency): the duty binds the vehicle's motion.
    s4: the posting by a public authority is the presence of a speed limit sign (the device
        quantifier over kind `speed_limit_sign`), the record's observable reading (status).
    s5: the sign governs (`dev_governs`) a region r of kind `travel_region` that x's footprint
        overlaps (`rel_occupies`) and that lies on a region h of kind `highway` (`st_on_way`).
    s3: the sign states a maximum (`dev_speed_limit_sign_kind` maximum, structure_maximum or zone;
        one atom, three spellings). Its limit is in effect on r (`inEffect`): where no speed limit
        beacon governs r, always; where a beacon governs r and s is the only speed limit sign
        governing r, while every beacon governing r flashes; otherwise (a beacon and two or more
        signs governing r) unknown, through `definedWhen`. The obligation re-binds every sign and
        region with the applicability's whole selection (`selection`) and holds `kin_speed x` at
        most `dev_speed_limit_sign_value s` for each.

  No choice beyond the record's: no narrowing of my own is declared.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_600_1c

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

def zeroMetres : Term := .lit Q.zero .metre

def vS : Arg := .var "s"
def vR : Arg := .var "r"

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- s3: the sign `s` states a maximum (a minimum states no rate the vehicle may not exceed). -/
def statesMaximum : Formula :=
  .or (.atom "dev_speed_limit_sign_kind" [vS, .lit "maximum"] [])
    (.or (.atom "dev_speed_limit_sign_kind" [vS, .lit "structure_maximum"] [])
         (.atom "dev_speed_limit_sign_kind" [vS, .lit "zone"] []))

/-- s5: region `r` lies on a highway. -/
def onHighway : Formula :=
  .existsRegion (.lit "highway") "h" (.atom "st_on_way" [vR, .var "h"] [])

/-- s3: no speed limit beacon governs `r`. -/
def noBeacon : Formula :=
  .forallDevice (.lit "speed_limit_beacon") "b" (.not (.atom "dev_governs" [.var "b", vR] []))

/-- s3: `s` is the only speed limit sign governing `r`. -/
def onlySign : Formula :=
  .forallDevice (.lit "speed_limit_sign") "s2"
    (.implies (.atom "dev_governs" [.var "s2", vR] []) (.same (.var "s2") vS))

/-- s3: every speed limit beacon governing `r` flashes. -/
def beaconsFlash : Formula :=
  .forallDevice (.lit "speed_limit_beacon") "b"
    (.implies (.atom "dev_governs" [.var "b", vR] [])
              (.atom "dev_speed_limit_beacon_flashing" [.var "b"] []))

/-- s3: the limit of `s` is in effect on `r`: always where no beacon governs `r`; while every
    beacon flashes where `s` is the only sign governing `r`; unknown otherwise. -/
def inEffect : Formula :=
  .definedWhen (.or noBeacon onlySign) beaconsFlash

/-- The whole selection of sign `s` and region `r` (s3, s4, s5). -/
def selection : Formula :=
  .and statesMaximum
    (.and (.atom "dev_governs" [vS, vR] [])
      (.and onHighway
        (.and (.atom "rel_occupies" [vX, vR] [])
              inEffect)))

/-- Applicability: s4 (condition): by a public authority; s5 (condition): for the particular portion of highway being traversed. -/
def applicability : Formula :=
  .existsDevice (.lit "speed_limit_sign") "s"
    (.existsRegion (.lit "travel_region") "r" selection)

/-- Obligation: s3 (obligation): (c) A rate of speed greater than that posted -/
def obligation : Formula :=
  .forallDevice (.lit "speed_limit_sign") "s"
    (.forallRegion (.lit "travel_region") "r"
      (.implies selection
        (.cmp (.measure "kin_speed" [vX]) .le (.measure "dev_speed_limit_sign_value" [vS]))))

def rule : Rule :=
  { id := "NRS_484B_600_1c"
    laws := ["NRS-484B-600-1c"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    purposes := [.deviceInstruction]
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_600_1c
