/-
  NRS_484B_307_6a — NRS-484B-307-6a

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    i1 (boilerplate): 6.
    i2 (trigger): Where the signal is a steady yellow signal alone:
    i3 (boilerplate): (a)
    i4 (subject): Vehicular traffic facing the signal
    i5 (condition): is thereby warned that the related green movement is being terminated or that a steady red indication will be exhibited immediately thereafter,
    i6 (subject): and such vehicular traffic
    i7 (obligation): must not enter the intersection when the red signal is exhibited.

  Elements (span → atoms, derived):
    i2: atoms ['dev.traffic_signal', 'dev.governs', 'rel.occupies', 'st.lane_enters', 'st.travel_region'], derived []
    i4: atoms ['ru.aggregate=DEF-NRS-484A-285::traffic', 'dev.governs', 'dev.traffic_signal', 'rel.occupies', 'st.lane_enters', 'st.travel_region'], derived []
    i6: atoms ['ru.aggregate=DEF-NRS-484A-285::traffic'], derived []
    i7: atoms ['rel.occupies', 'st.intersection', 'dev.traffic_signal', 'dev.governs'], derived []

  How each span is written:
    i4/i6 (class): `ru_aggregate x "DEF-NRS-484A-285::traffic"`.
    i4 (facing the signal): an intersection `i` (st.intersection), a carrier `c` (st.travel_region)
      with `st_lane_enters c i` that x occupies at the judged observation or at the one before
      (`occ c ∨ rises (¬ occ c)`), and a traffic signal head `s` with `dev_governs s c`.
    i2 (steady yellow alone): `s` shows circular_yellow and none of the other states the
      `dev.traffic_signal` contract enumerates (every circular, flashing, dark, unknown and arrow
      state, each arrow in each direction), at an observation at which x occupied c, x occupying
      c or i at every observation since: `since (occ c ∨ occ i) (occ c ∧ yellowAlone s)`.
    i5: the node's residue; nothing written.
    i7 (must not enter the intersection when the red signal is exhibited): at the judged
      observation, not (x's occupancy of i rises ∧ s shows circular_red). The obligation repeats
      the whole selection of (i, c, s) of the applicability as the antecedent, quantified over
      every such selection, so the duty is owed through every head governing every carrier x
      occupies (rule 3c).
    The entry (i7's words) is written in the obligation, where its span lies, so a road user that
    faced the steady yellow alone and does not enter complies (the record's `branch_2`).

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_307_6a

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

def zeroMetres : Term := .lit Q.zero .metre

def vC : Arg := .var "c"
def vI : Arg := .var "i"
def vS : Arg := .var "s"

/-- x occupies region `r`. -/
def occ (r : Arg) : Formula := .atom "rel_occupies" [vX, r] []

/-- Head `s` shows the state spelled `ind`. -/
def shows (ind : String) : Formula := .atom "dev_traffic_signal_shows" [vS, .lit ind] []

/-- Every state of the `dev.traffic_signal` contract other than circular_yellow. -/
def otherStates : List String :=
  ["circular_green", "circular_red", "flashing_red", "flashing_yellow", "dark", "unknown"]
  ++ (["left", "right", "straight", "u_turn"].flatMap fun d =>
        ["green_arrow(" ++ d ++ ")", "yellow_arrow(" ++ d ++ ")", "red_arrow(" ++ d ++ ")",
         "flashing_yellow_arrow(" ++ d ++ ")"])

/-- i2: the head shows a steady circular yellow and no other state at once. -/
def yellowAlone : Formula :=
  otherStates.foldl (fun acc ind => .and acc (.not (shows ind))) (shows "circular_yellow")

/-- i4: x occupies carrier c here or at the observation before. -/
def onCarrier : Formula := .or (occ vC) (.rises (.not (occ vC)))

/-- i2/i4: x faced the steady yellow alone of head s on carrier c, staying on c or in i since. -/
def facedYellow : Formula := .since (.or (occ vC) (occ vI)) (.and (occ vC) yellowAlone)

/-- The selection of (i, c, s) both formulas state. -/
def selection : Formula :=
  .and onCarrier
    (.and (.atom "st_lane_enters" [vC, vI] [])
      (.and (.atom "dev_governs" [vS, vC] []) facedYellow))

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-285::traffic -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-285::traffic"] []

/-- Applicability: i2 (trigger): Where the signal is a steady yellow signal alone:; i5 (condition): is thereby warned that the related green movement is being terminated or that a steady red indication will be exhibited immediately thereafter, -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i"
    (.existsRegion (.lit "travel_region") "c"
      (.existsDevice (.lit "traffic_signal") "s" selection))

/-- Obligation: i7 (obligation): must not enter the intersection when the red signal is exhibited. -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.forallRegion (.lit "travel_region") "c"
      (.forallDevice (.lit "traffic_signal") "s"
        (.implies selection
          (.not (.and (.rises (occ vI)) (shows "circular_red"))))))

def rule : Rule :=
  { id := "NRS_484B_307_6a"
    laws := ["NRS-484B-307-6a"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    purposes := [.deviceInstruction]
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := ["The words state what the steady yellow tells the traffic facing it (a warning of the coming red); they add no condition: the prohibition that follows is the same whether or not the traffic heeds or receives the warning."]  -- the node's, verbatim; not yours to change
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_307_6a
