module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Markup
import OAI.NumberTheory.Langlands.LatticeModifications.RatesSnow
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose

/-!
# Quotes at paint width
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open CategoryTheory.Langlands

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


structure Quote (m : Micro) (L W u : ℝ) : Prop where
  counter : Counter (Rates.rawCap m) u (u * W)
  margin : L * (u / Rates.rawCap m) + u / Rates.rawCap m ≤ 2 * m.coldFee u
  toll : Rates.super m * u ≤ m.coldTol u

open Real in
lemma quote {W : ℝ} (hW : 0 < W) (L) :
    ∀ᶠ m in comap Micro.M atTop, ∀ u > 0, Quote m L W u := by
  have y : Tendsto (fun m => √m.lg) (comap Micro.M atTop) atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_comap)
  filter_upwards [rawCap_top.eventually_ge_atTop W,
    rawCap_top.inv_tendsto_atTop.eventually (ge_mem_nhds hW),
    Micro.lg_charge (100:ℕ) 0.001 1 (by norm_num),
    ((tendsto_exp_div_rpow_atTop 100000).comp y).eventually_ge_atTop (L+1)]
    with m up dn tol fee u hu
  refine ⟨⟨hu,by rw [div_eq_mul_inv]; gcongr; exact dn,by gcongr⟩,?_,?_⟩
  · have h : L + 1 ≤ m.lg ^ (-50000:ℝ) * Rates.rawCap m := by
      rw [mul_comm,rpow_neg m.lg_pos.le, ← div_eq_mul_inv]
      change L+1 ≤ Rates.rawCap m / (√m.lg) ^ (100000:ℝ) at fee
      rwa [sqrt_eq_rpow, ← rpow_mul m.lg_pos.le, show (1/2:ℝ)*100000 = 50000 by norm_num] at fee
    calc
      _ = u * ((L+1) / Rates.rawCap m) := by ring
      _ ≤ u * m.lg ^ (-50000:ℝ) := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (Rates.rawCap_pos _)).mpr h) hu.le
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [one_mul, rpow_natCast] at tol
    rw [Rates.super, pot, ← exp_neg, mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg tol)) hu.le

private lemma paid_all
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [SemTensor C]
    [LocalCore C] [TailTensor C] {X : C} {ι : Type} [Fintype ι]
    {s : ι → Sb X} {H mass tol : ℝ} {low high : ι → ℝ}
    (h : Insertion.Terms s 1 H mass tol (fun z l r => l = low z ∧ r = high z))
    (ht : 0 ≤ tol) :
    Pays H s mass low high tol := by
  have h' := h Finset.univ (fun z => low z) (fun z => high z) (fun _ => ⟨rfl,rfl⟩)
  simp only [one_mul] at h'
  exact h'.reindex ht (fun z => ⟨z,Finset.mem_univ _⟩)

namespace Antenna.Markup

variable [GenericKit.{0}] [VelocityKit.{0}] {a : Antenna S B b f t}
  {θ α : ℝ} {h : a.s.Wears D} {i : a.I} {c : a.Center i}
  {client : Client b D} {s : Skating S f D (a.s.m D i) θ α}
  {air K n L e X} (z : a.Glide h c client s.skater air K n L)
  (gl : a.Glazed c air s.rink e X)

include z gl

lemma paid {u W near} (M : a.Markup h c s u near)
    (q : Quote (a.s.m D i) L W u)
    {optic : Optic (a.ear i) S (a.s.stock D i)}
    (watched : ∃ b, optic.Shows b ∧ s.request.Acts t c b)
    {ι : Type} [Fintype ι] (x : ι → a.s.sites D i)
    (d : ι → S.clock.Osc → ℝ) (l h' : ι → ℝ)
    (allows : ∀ y, a.s.r.Allows D.hull n i (x y))
    (low : ∀ y, l y ≤ 0 ∨ near (x y) (d y) ∧ l y ≤ M.pitch ⬝ᵥ d y - 2 * (a.s.m D i).coldFee u)
    (high : ∀ y, u*W ≤ h' y ∨ a.ClearPass h c client s.skater K e X (x y) ∧
      near (x y) (d y) ∧ M.pitch ⬝ᵥ d y + 2 * (a.s.m D i).coldFee u ≤ h' y) :
    Pays (u*W) (fun y => Optic.image optic (u*W) (a.s.music D i (x y))) (a.s.stock D i).target l h'
      ((a.s.stock D i).target * (a.s.m D i).coldTol u) := by
  have up := q.counter.pos
  have margin := (add_le_add_left (mul_le_mul_of_nonneg_right z.sound.near.count
    (div_nonneg up.le (Rates.rawCap_pos (a.s.m D i)).le)) _).trans q.margin
  have tol : 0 ≤ (a.s.stock D i).toll u :=
    mul_nonneg (mul_nonneg (a.s.stock D i).target_pos.le (super_pos _).le) up.le
  refine Pays.mono (paid_all (M.terms z gl q.counter margin watched x _ ?_) tol)
    (a.s.stock D i).target_pos.le le_rfl le_rfl le_rfl ?_
  · rintro y _ _ ⟨rfl,rfl⟩
    exact ⟨allows _, (low y).imp_right fun p => ⟨_,p.1,by rw [dotProduct_comm]; exact p.2⟩,
      (high y).imp_right fun p => ⟨p.1,_,p.2.1,by rw [dotProduct_comm]; exact p.2.2⟩⟩
  · rw [Stock.toll,mul_assoc]
    exact mul_le_mul_of_nonneg_left q.toll (a.s.stock D i).target_pos.le

end Antenna.Markup
end OAI.NumberTheory.Langlands.LatticeModifications.Point
