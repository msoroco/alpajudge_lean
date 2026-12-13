/-
  NRS_484B_600_1a — NRS-484B-600-1a

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (subject): 1. It is unlawful for any person to drive or operate a vehicle of any kind or character
    s2 (boilerplate): at:
    s3 (obligation): (a) A rate of speed greater than
    s4 (standard): is reasonable or proper, having due regard for
    s5 (condition): the traffic,
    s6 (standard): surface and width of the highway, the weather and other highway conditions.

  Elements (span → atoms, derived):
    s1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s3: atoms ['kin.speed'], derived []
    s5: atoms ['ru.aggregate=DEF-NRS-484A-285::traffic', 'rel.occupies', 'st.highway', 'rel.surface_gap'], derived ['drv.interaction.following']

  How each is written.
    s1: the class of x is `ru_aggregate x "DEF-NRS-484A-320::vehicle"`; 'drive or operate' is the
        record's observable reading (the vehicle's own motion), so the rule is judged on x's
        kinematics. The applicability is `tt`: the record judges the rule at every observation of
        a vehicle; the traffic of s5 is no trigger but the domain of the traffic bound (4) below,
        which a scene with no such road user meets.
    s3: v = `kin_speed x`; every bound below is a bound on v, so 'greater than' the reasonable
        speed is any bound failing.
    s4 + s5 (traffic, time-headway model): for every road user y, not x, of the traffic aggregate
        (`ru_aggregate y "DEF-NRS-484A-285::traffic"`), whose footprint overlaps some highway
        (`existsRegion highway h, rel_occupies y h`) and that x follows
        (`drv_interaction_following x y` with p.same_direction_tolerance), the surface gap
        (`rel_surface_gap x y`, the distance, no component) is at least v times the headway the
        surface selects (Term.cond: ice/snow → ice, else wet road or precipitation → wet, else dry).
    s6 (stopping): the stopping distance (`drv_motion_stopping_distance x` with
        p.basic_speed_reaction_time and a deceleration the surface selects) is a Term.cond over
        three calls, each with constant parameters. It is at most `env_visibility` and, for every
        lane l x's footprint overlaps (`rel_occupies x l`), at most `st_sight_distance l`.
    s6 (curve): v · v · `st_curvature x` ≤ p.basic_speed_lateral_accel.
    s6 (width): for every lane l x's footprint overlaps, v · p.basic_speed_lateral_clearance_rate
        ≤ `st_lane_width l` − `kin_extent x "width"` (the full width).

  Choice the record left open (declared in `narrowings`):
    s6: `st.sight_distance` is an attribute of a region, not of a road user; 'the sight distance at
        x' is read as the sight distance recorded on each lane x's footprint overlaps (the same lane
        selection as the width bound), so the stopping bound against it is required at every such
        lane. Where x occupies no lane, no sight distance is read.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_600_1a

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- Quantifier variables. -/
def vY : Arg := .var "y"
def vH : Arg := .var "h"
def vL : Arg := .var "l"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pBasicSpeedDecelDry : Term := .param "p.basic_speed_decel_dry"
def pBasicSpeedDecelIce : Term := .param "p.basic_speed_decel_ice"
def pBasicSpeedDecelWet : Term := .param "p.basic_speed_decel_wet"
def pBasicSpeedLateralAccel : Term := .param "p.basic_speed_lateral_accel"
def pBasicSpeedLateralClearanceRate : Term := .param "p.basic_speed_lateral_clearance_rate"
def pBasicSpeedReactionTime : Term := .param "p.basic_speed_reaction_time"
def pFollowingHeadwayDry : Term := .param "p.following_headway_dry"
def pFollowingHeadwayIce : Term := .param "p.following_headway_ice"
def pFollowingHeadwayWet : Term := .param "p.following_headway_wet"
def pSameDirectionTolerance : Term := .param "p.same_direction_tolerance"

def zeroMetres : Term := .lit Q.zero .metre

/-- Surface conditions (s6 'surface', 'the weather'). -/
def iceOrSnow : Formula := .atom "env_ice_or_snow" [] []
def wetOrPrecipitation : Formula :=
  .or (.atom "env_wet_road" [] []) (.atom "env_precipitation" [] [])

/-- s3: x's rate of speed. -/
def speedX : Term := .measure "kin_speed" [vX]

/-- s6 stopping model: the stopping distance under a deceleration. -/
def stoppingAt (decel : Term) : Term :=
  .quantity "drv_motion_stopping_distance" [vX] [pBasicSpeedReactionTime, decel]

/-- s6: the stopping distance under the deceleration the surface selects. -/
def stopping : Term :=
  .cond iceOrSnow (stoppingAt pBasicSpeedDecelIce)
    (.cond wetOrPrecipitation (stoppingAt pBasicSpeedDecelWet) (stoppingAt pBasicSpeedDecelDry))

/-- s4: the time headway the surface selects. -/
def headway : Term :=
  .cond iceOrSnow pFollowingHeadwayIce
    (.cond wetOrPrecipitation pFollowingHeadwayWet pFollowingHeadwayDry)

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- Applicability: judged at every observation of a vehicle (the record's applicability); the
    traffic of s5 is the domain of the traffic bound in the obligation. -/
def applicability : Formula := .tt

/-- s6 (1, visibility): stopping distance at most the visibility distance. -/
def stoppingVisibility : Formula :=
  .cmp stopping .le (.measure "env_visibility" [])

/-- s6 (2, curve): speed squared times the curvature at x at most the lateral bound. -/
def curveBound : Formula :=
  .cmp (.mul (.mul speedX speedX) (.measure "st_curvature" [vX])) .le pBasicSpeedLateralAccel

/-- s6 (1, sight; 3, width): at every lane x's footprint overlaps, the stopping distance is at
    most the lane's sight distance and the lane width less x's width is at least the speed-scaled
    clearance. -/
def laneBounds : Formula :=
  .forallRegion (.lit "lane") "l"
    (.implies (.atom "rel_occupies" [vX, vL] [])
      (.and
        (.cmp stopping .le (.measure "st_sight_distance" [vL]))
        (.cmp (.mul speedX pBasicSpeedLateralClearanceRate) .le
          (.sub (.measure "st_lane_width" [vL]) (.measure "kin_extent" [vX, .lit "width"])))))

/-- s4 + s5 (4, traffic): every road user of the traffic aggregate on a highway that x follows
    is at a surface gap of at least the speed times the selected headway. -/
def trafficBound : Formula :=
  .forallUser "y"
    (.implies
      (.and (.not (.same vX vY))
        (.and (.atom "ru_aggregate" [vY, .lit "DEF-NRS-484A-285::traffic"] [])
          (.and (.existsRegion (.lit "highway") "h" (.atom "rel_occupies" [vY, vH] []))
            (.derived "drv_interaction_following" [vX, vY] [pSameDirectionTolerance]))))
      (.cmp (.measure "rel_surface_gap" [vX, vY]) .ge (.mul speedX headway)))

/-- Obligation: s3 (obligation): (a) A rate of speed greater than; s4 (standard): is reasonable or proper, having due regard for; s6 (standard): surface and width of the highway, the weather and other highway conditions. -/
def obligation : Formula :=
  .and stoppingVisibility (.and curveBound (.and laneBounds trafficBound))

def rule : Rule :=
  { id := "NRS_484B_600_1a"
    laws := ["NRS-484B-600-1a"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "reasonable or proper, having due regard for (the traffic)"
          concepts := ["drv.interaction.following", "env.ice_or_snow", "env.precipitation", "env.wet_road", "kin.speed", "rel.surface_gap"]
          params := ["p.following_headway_dry", "p.following_headway_wet", "p.following_headway_ice", "p.same_direction_tolerance"]
          convention := "Time-headway model (two-second rule and its wet and icy multiples): a speed is reasonable or proper for the traffic where, for every road user y of the traffic aggregate on a highway that x follows (drv.interaction.following with p.same_direction_tolerance), rel.surface_gap(x, y) is at least x's speed (kin.speed) times the headway the surface selects: p.following_headway_ice where env.ice_or_snow holds, else p.following_headway_wet where env.wet_road or env.precipitation holds, else p.following_headway_dry (a Term.cond, decided wherever every selection decides it alike). The gap and the speed enter the bound, so it moves with the degree of the traffic's closeness. The standard is the whole duty: surrogate; the bounds of s6 are joined to this one by 'and'."
          surrogate := true }
      , { standard := "surface and width of the highway, the weather and other highway conditions"
          concepts := ["drv.motion.stopping_distance", "env.ice_or_snow", "env.precipitation", "env.visibility", "env.wet_road", "kin.extent", "kin.speed", "rel.occupies", "st.curvature", "st.lane", "st.lane_width", "st.sight_distance"]
          params := ["p.basic_speed_reaction_time", "p.basic_speed_decel_dry", "p.basic_speed_decel_wet", "p.basic_speed_decel_ice", "p.basic_speed_lateral_accel", "p.basic_speed_lateral_clearance_rate"]
          convention := "Stopping-sight-distance model (AASHTO Green Book): the stopping distance at x's speed (drv.motion.stopping_distance with p.basic_speed_reaction_time and a deceleration the surface selects: p.basic_speed_decel_ice where env.ice_or_snow holds, else p.basic_speed_decel_wet where env.wet_road or env.precipitation holds, else p.basic_speed_decel_dry) is at most the smaller of the sight distance at x (st.sight_distance) and the visibility distance (env.visibility). Curve side-friction model: speed squared times st.curvature at x is at most p.basic_speed_lateral_accel. Lateral clearance model: for every lane x's footprint overlaps (rel.occupies, st.lane), the lane width (st.lane_width) less x's width (kin.extent) is at least speed times p.basic_speed_lateral_clearance_rate. Each magnitude enters its bound, so each bound moves with the degree of its factor; each surface selection is a Term.cond, decided wherever every selection decides it alike. Surrogate, joined by 'and' to the bound of s4."
          surrogate := true } ]
    residues := []  -- the node's, verbatim; not yours to change
    narrowings :=
      [ { span := "s6"
          why := "st.sight_distance is recorded on a region, not on a road user: 'the sight distance at x' is read as the sight distance of each lane x's footprint overlaps (rel.occupies, st.lane), the same lanes the width bound reads, and the stopping distance is held to it at every such lane; where x occupies no lane no sight distance is read."
          kind := "reading" } ]
    surrogate := true
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_600_1a
