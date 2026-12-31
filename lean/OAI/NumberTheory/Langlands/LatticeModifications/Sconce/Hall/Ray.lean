module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Radius
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Spatter
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.Sigma

/-!
# Rays to radial income

Just produce secant arrays; attainment at a domain passes to lower
clips there without requiring any upper price bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}


structure Bandwidth (w : h.shape.Depths) (v : S.clock.Osc → ℝ) : Prop where
  dim : Fintype.card S.clock.Osc = h.shape.dim
  jac : ∏ i, v i = w.jacobian
  native : w.Native

namespace Radial

def Ray (m : Radial h) (Q : Reserve) (w : h.shape.Depths) (v : S.clock.Osc → ℝ)
    (t C : ℝ) : Prop :=
  ∀ a b c ε : ℝ, 0 < a → a < b → b < c → c ≤ t → 0 < ε →
    ∃ budget : ℝ, ∃ P : ∀ i, h.pose i → Prop, u.U.sees {x | P x.1 x.2} ⊆ m.reach w C ∧
      ∀ᶠ i in u.U.f,
        Glint (h.capsule Q) u.v i (P i) (C*b) (C*c) (budget*m.area*h.sig i)
          ((1-ε) * (C*(c-b)) * (simplexVol v a * m.area) * h.sig i)

lemma area_nn (m : Radial h) : 0 ≤ m.area :=
  Finset.sum_nonneg (fun _ _ => Plaque.Geo.Foot.area_nonneg _)

lemma sig_lim : Tendsto h.sig u.U.f (𝓝 h.σ) := h.valid.s.sigma

variable [Serre.Available.{0}]
variable {m : Radial h} {Q : Reserve} {w : h.shape.Depths}
  {v : S.clock.Osc → ℝ} {t C : ℝ}

lemma Ray.gain (g : m.Ray Q w v t C) (width : Bandwidth (h := h) w v)
    (tp : 0 < t) (cp : 0 < C) : m.Gain Q w t C := by
  intro x cov
  let k := h.σ * m.area / h.shape.dim.factorial / w.jacobian

  have kn : 0 ≤ k := by
    unfold k
    have := m.area_nn
    have := h.sigma_pos
    have := width.native.jacobian_pos
    positivity
  have ee : h.σ * m.energy w C t =
      C*k*t^(h.shape.dim+1)/(h.shape.dim+1 : ℝ) := by
    rw [Radial.energy,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    unfold k
    ring
  rw [ee]
  refine clip_stairs tp cp kn (by apply Snapshot.rk_bot) ?_
  intro a b c ap ab bc ct ε ep
  obtain ⟨budget,pred,sub,ev⟩ := g a b c ε ap ab bc ct ep
  have cov' := OrderSheet.covers_lower cov (mul_nonneg cp.le (sub_nonneg.mpr ct))
  rw [show C*t-C*(t-c) = C*c by ring] at cov'
  have e : k * a ^ h.shape.dim = simplexVol v a * m.area * h.σ := by
    unfold k
    simp only [simplexVol,width.dim,ite_eq_right (not_le_of_gt ap),width.jac]
    ring
  rw [e,← mul_assoc,show C*(c-b) = C*c-C*b by ring]
  rw [mul_sub C] at ev
  exact glimmer sub (mul_le_mul_of_nonneg_left bc.le cp.le)
    (sig_lim.const_mul _) (sig_lim.const_mul _) ev cov'

end Radial
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
