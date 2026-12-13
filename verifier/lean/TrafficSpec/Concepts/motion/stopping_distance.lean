/-
  drv.motion.stopping_distance — The distance (m) road user x would travel from this observation until at rest if it kept its present speed for the formal reaction_time and then decelerated uniformly at the formal deceleration: speed times reaction_time plus speed squared divided by twice the deceleration, with speed its measured speed (kin.speed, m/s). Unknown where the speed is not observed. A magnitude computed from the present speed under a model at one observation. Not denoted: an observed stop, the road user's actual braking capability, the distance to any obstacle, or the distance within which it can see (st.sight_distance).

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    its measured speed (kin.speed, m/s): atoms ['kin.speed'], concepts []

  Literals the contract states (declared; written through a `Units` constructor):
    2 ratio — the factor of uniform-deceleration kinematics: a body decelerating uniformly at a from speed v comes to rest in v squared over 2a

  No magnitude below is this file's own: parameters are formals the caller fills.

  The writing: body = speed · reaction_time + (speed · speed) / (2 · deceleration), with speed the
  measured atom kin_speed on x. The expression is the contract's own formula; no reading was chosen
  beyond it, so no narrowing is declared. The divisor is the formal parameter times the declared
  literal, so the quotient is unknown only where the caller passes a zero deceleration (Term.div),
  and the whole term is unknown wherever kin_speed of x is unobserved.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.stopping_distance

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pReactionTime : Term := .param "reaction_time"
def pDeceleration : Term := .param "deceleration"

/-- "its measured speed (kin.speed, m/s)": the measured atom on x; unknown where unobserved. -/
def speed : Term := .measure "kin_speed" [aX]

/-- The declared literal 2 (ratio), the factor of uniform-deceleration kinematics. -/
def two : Term := .lit (Units.ratio 2 1) .ratio

/-- "speed times reaction_time plus speed squared divided by twice the deceleration": the divisor
    is a formal parameter, never a measured atom. -/
def body : Term :=
  .add (.mul speed pReactionTime)
       (.div (.mul speed speed) (.mul two pDeceleration))

def concept : Concept :=
  { id := "drv.motion.stopping_distance"
    contract := "The distance (m) road user x would travel from this observation until at rest if it kept its present speed for the formal reaction_time and then decelerated uniformly at the formal deceleration: speed times reaction_time plus speed squared divided by twice the deceleration, with speed its measured speed (kin.speed, m/s). Unknown where the speed is not observed. A magnitude computed from the present speed under a model at one observation. Not denoted: an observed stop, the road user's actual braking capability, the distance to any obstacle, or the distance within which it can see (st.sight_distance)."
    definition := none
    args := [("x", .track)]
    params := [⟨"reaction_time", .second⟩, ⟨"deceleration", .metrePerSecondSq⟩]
    body := .quantity body
    residues := []  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.stopping_distance
