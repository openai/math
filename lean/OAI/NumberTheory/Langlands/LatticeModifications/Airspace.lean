module

public import OAI.NumberTheory.Langlands.LatticeModifications.Banner
public import OAI.NumberTheory.Langlands.LatticeModifications.Spire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CollarSurvey

/-!
# Contact bands in a spire

An `Airspace s` chooses integral fan weights and a depth parameter.
It's convenient to make this choice even when only rational speeds
are relevant (it fixes a grid on which to survey the link).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup FieldSetup.Scope Wall Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}

namespace Spire

abbrev Balanced (s : Spire l) := s.q.Balanced false

abbrev Pair (s : Spire l) := s.q.Pair × s.q.Pair

def Stays.pair {s : Spire l} {y : ℕ → S.QuakeShape} {v : Venue l y}
    (h : s.Stays v) (P : v.Pose s.slots) : s.Pair := (h.left P,h.right P)

end Spire

structure Airspace (s : Spire l) where
  balanced : s.Balanced
  fan : Fan (s.q.oneShape false balanced)
  t : unitBall l.field.K

namespace Airspace

variable {s : Spire l} (a : Airspace s)

abbrev shape := s.q.oneShape false a.balanced
abbrev scene := s.q.oneScene false a.balanced

abbrev season (n : ℕ) : Season a.fan l.field := ⟨a.scene,a.t,n⟩

def single (x : s.q.Pair) : a.scene.Strings := fun _ => x.string false

def pair (x : s.Pair) : a.scene.duo.Strings :=
  Scene.twice (a.single x.1) (a.single x.2)

/-- An aligned pair for a survey at period `n` with mask `Ω`. -/
def holds (n : ℕ) (Ω : Set (Offset S.n F)) (x : s.Pair) : Prop :=
  s.Gateway Ω x.1 x.2 ∧ a.pair x ∈ (a.season n).here

def panel : a.shape.Panel ≃ S.clock.Panel where
  toFun j := (s.q.arr false).panelEquiv j.2
  invFun i := ⟨(), (s.q.arr false).panelEquiv.symm i⟩
  left_inv := by
    rintro ⟨⟨⟩,j⟩
    exact congrArg (Sigma.mk ()) ((s.q.arr false).panelEquiv.left_inv j)
  right_inv := (s.q.arr false).panelEquiv.right_inv

structure Valid : Prop where
  sane : s.Sane
  nonzero : a.t ≠ 0
  small : ‖a.t‖ < 1
  speed v : (a.fan.vec () v : ℝ) / a.fan.W = (s.q.arr false).boxSpeed p s.w v

namespace Valid

variable {a} (h : a.Valid)
include h

lemma panel_speed (j : a.shape.Panel) : a.fan.speed j = s.w (a.panel j) := by
  rcases j with ⟨⟨⟩,j⟩
  exact (h.speed _).trans ((s.q.arr false).boxSpeed_out _ _ _)

lemma link_iff (t : ℝ) (x y : s.q.Pair) :
    a.fan.Link a.scene t (a.single x) (a.single y) ↔
      s.q.Contact s.w t (x.string false) (y.string false) := by
  have e : a.fan.depths t () = fun v => (s.q.arr false).boxSpeed p s.w v * t := by
    funext v
    rw [← h.speed]
    unfold Fan.depths
    ring
  unfold Fan.Link Scene.Near
  exact ⟨fun g => by have k := g (); rw [e] at k; exact k,
    fun g ⟨⟩ => by rw [e]; exact g⟩

lemma linked_iff_holds {y : ℕ → S.QuakeShape} {v : Venue l y}
    (g : s.Stays v) (P : v.Pose s.slots) (n Ω) :
    P.Linked s.x s.y s.w (a.season n).start Ω ↔
      a.holds n Ω (g.pair P) := by
  rw [g.linked_iff, ← h.link_iff]
  rfl

lemma radius_pos : 0 < a.fan.radius (-Real.log ‖a.t‖) :=
  a.fan.radius_pos <| neg_pos.mpr <| Real.log_neg (norm_pos_iff.mpr h.nonzero) h.small

lemma tendsto_start : Tendsto (fun n => (a.season n).start) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const h.radius_pos

end Valid

end Airspace

end OAI.NumberTheory.Langlands.LatticeModifications
