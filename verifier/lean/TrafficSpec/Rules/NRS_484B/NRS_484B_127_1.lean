/-
  NRS_484B_127_1 — NRS-484B-127-1

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    c0 (boilerplate): 1.
    c1 (subject): The driver of a vehicle
    c2 (obligation): shall not follow another vehicle
    c3 (standard): more closely than is reasonable and prudent, having due regard for the speed of such vehicles and the traffic upon and the condition of the highway

  Elements (span → atoms, derived):
    c1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    c2: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived ['drv.interaction.following']

  How each is written:
    c1: binder x, class `ru_aggregate x DEF-NRS-484A-320::vehicle`; 'driver' is the record's
        observable (agency) reading, not restated.
    c2: "another vehicle" is a user quantifier `y`, distinct from x (`.same` negated), of the same
        admitted aggregate, followed by x (`drv_interaction_following x y` with
        p.same_direction_tolerance). The applicability is that some such y exists; the obligation
        quantifies over every such y, so the gap is kept to each vehicle x follows.
    c3 (operationalization, surrogate): `rel_surface_gap x y` (the distance, no component
        selector: the contract's 'distance between the nearest points') `≥ kin_speed x ×
        headway`, the headway a `Term.cond`: p.following_headway_ice where env_ice_or_snow, else
        p.following_headway_wet where env_wet_road, else p.following_headway_dry.
    No choice beyond the record's narrowings was needed; no narrowing is declared.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_127_1

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pFollowingHeadwayDry : Term := .param "p.following_headway_dry"
def pFollowingHeadwayIce : Term := .param "p.following_headway_ice"
def pFollowingHeadwayWet : Term := .param "p.following_headway_wet"
def pSameDirectionTolerance : Term := .param "p.same_direction_tolerance"

def zeroMetres : Term := .lit Q.zero .metre

/-- The road user followed, bound inside the rule by a user quantifier. -/
def vY : Arg := .var "y"

/-- The admitted aggregate the node claims for both the follower and the vehicle followed. -/
def aggVehicle : String := "DEF-NRS-484A-320::vehicle"

/-- c1: x is of the vehicle aggregate (the driver read through the vehicle, the record's
    observable reading). -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit aggVehicle] []

/-- c2: "another vehicle" — a road user y other than x, of the vehicle aggregate, that x follows
    (drv.interaction.following with p.same_direction_tolerance). -/
def followedVehicle : Formula :=
  .and (.not (.same vX vY))
    (.and (.atom "ru_aggregate" [vY, .lit aggVehicle] [])
      (.derived "drv_interaction_following" [vX, vY] [pSameDirectionTolerance]))

/-- Applicability: some such y is followed by x at the judged observation. -/
def applicability : Formula := .existsUser "y" followedVehicle

/-- c3: the headway selected by the surface — ice/snow, else wet, else dry. -/
def headway : Term :=
  .cond (.atom "env_ice_or_snow" [] []) pFollowingHeadwayIce
    (.cond (.atom "env_wet_road" [] []) pFollowingHeadwayWet pFollowingHeadwayDry)

/-- c3: the surface gap to y is at least x's speed times the selected headway. -/
def gapKept : Formula :=
  .cmp (.measure "rel_surface_gap" [vX, vY]) .ge
    (.mul (.measure "kin_speed" [vX]) headway)

/-- Obligation (c2 + c3): for every vehicle y that x follows, the time-headway gap is kept. -/
def obligation : Formula := .forallUser "y" (.implies followedVehicle gapKept)

def rule : Rule :=
  { id := "NRS_484B_127_1"
    laws := ["NRS-484B-127-1"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "more closely than is reasonable and prudent, having due regard for the speed of such vehicles and the traffic upon and the condition of the highway"
          concepts := ["env.ice_or_snow", "env.wet_road", "kin.speed", "rel.surface_gap"]
          params := ["p.following_headway_dry", "p.following_headway_wet", "p.following_headway_ice"]
          convention := "time-headway following rule: the surface gap to the followed vehicle (rel.surface_gap, 'distance between the nearest points of two bodies') is at least the follower's speed (kin.speed) times a headway selected by the surface: p.following_headway_ice where env.ice_or_snow holds, else p.following_headway_wet where env.wet_road holds, else p.following_headway_dry; the speed enters the bound as a magnitude, the surface condition selects among the bounds"
          surrogate := true } ]
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := true
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_127_1
