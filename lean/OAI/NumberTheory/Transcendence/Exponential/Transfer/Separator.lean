module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation
public import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerStep
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tickets and product-formula transfer via a dual separator
-/

@[expose] public section
noncomputable section

/-! ## Pass -/

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Dual TorusInterpolation

def Pass (X : Target) (B p : ℝ) (U : X.Index → ℂ) : Prop :=
  ∃ a : X.Index → Poly ℂ, ProbeOK (FTP X.layout) B p a ∧ specialize ℂ ∘ a = U

variable {X : Target} {B p B' p' : ℝ} {U V : X.Index → ℂ}

lemma Pass.mono (h : Pass X B p U) (hB : B ≤ B') (hp : p ≤ p') :
    Pass X B' p' U := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, fun φ hφ =>
    ⟨fun i => ((ha φ hφ).1 i).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hB),
      (ha φ hφ).2.mono hp⟩, rfl⟩

open MvPolynomial

private theorem norm_eval_le {σ : Type} (Φ : MvPolynomial σ ℤ)
    (z : σ → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖eval₂ (Int.castRingHom ℂ) z Φ‖ ≤ ∑ d ∈ Φ.support, |((Φ.coeff d : ℤ) : ℝ)| := by
  rw [eval₂_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  simp [Complex.norm_intCast, norm_prod, norm_pow, hz]


lemma Ticket.pass (h : Ticket X B p U) : Pass X B p U := by
  obtain ⟨σ, Φ, hb, hp, z, rfl⟩ := h
  let a (i : X.Index) := eval₂Hom (Int.castRingHom (Poly ℂ))
    (fun j => MvPolynomial.X (z j)) (Φ i)
  have ev (φ : Poly ℂ →+* ℂ) (i : X.Index) :
      φ (a i) = eval₂ (Int.castRingHom ℂ) (fun j => φ (MvPolynomial.X (z j))) (Φ i) := by
    simp [a, eval₂_comp_left, Function.comp_def,
      Subsingleton.elim (φ.comp (Int.castRingHom (Poly ℂ))) (Int.castRingHom ℂ)]
  refine ⟨a, ?_, ?_⟩
  · intro φ hφ
    constructor
    · intro i
      rw [ev]
      exact (norm_eval_le _ _ (fun _ => hφ _)).trans (hb i)
    · simpa only [Function.comp_def, ev] using hp (fun j => φ (MvPolynomial.X (z j)))
  · funext i
    rw [Function.comp_apply, ev]
    simp [specialize_X]


variable [Flat.Laws]

lemma Pass.add (hw : width X.support ≤ 3) (hU : Pass X B p U) (hV : Pass X B p V) :
    Pass X (B + 1) (p + 3) (U + V) := by
  obtain ⟨a, ha, rfl⟩ := hU
  obtain ⟨b, hb, rfl⟩ := hV
  refine ⟨a + b, fun φ hφ => ⟨fun i => ?_, ?_⟩, funext fun i => map_add _ _ _⟩
  · rw [Pi.add_apply, map_add, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0), mul_two]
    exact (norm_add_le _ _).trans (add_le_add ((ha _ hφ).1 i) ((hb _ hφ).1 i))
  · simpa [Function.comp_def, Pi.add_def] using
      Flat.Laws.add _ hw (ha _ hφ).2 (hb _ hφ).2

lemma Pass.smul (hU : Pass X B p U) (c : ℂ) :
    Pass X B p (c • U) := by
  obtain ⟨a, ha, rfl⟩ := hU
  refine ⟨fun i => MvPolynomial.X c * a i, fun φ hφ => ⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [map_mul, norm_mul, hφ, one_mul]
    exact (ha _ hφ).1 i
  · simpa [Function.comp_def, Pi.smul_def] using
      Flat.Laws.smul (ha _ hφ).2 (φ (MvPolynomial.X c))
  · funext i
    simp [specialize_X]

lemma Pass.any (hX : Format X B) (U) :
    Pass X 0 (X.cost + 3 * B) U :=
  ⟨fun i => MvPolynomial.X (U i), fun φ hφ =>
    ⟨fun i => by rw [hφ, Real.rpow_zero], Flat.Laws.anyPrice _ hX.1 hX.2 _⟩,
    funext fun _ => specialize_X _⟩

lemma Pass.target (X : Target) : Pass X 0 X.cost (fun i => X.Y i) := by
  refine ⟨fun i => X.Y i, fun φ _ => ⟨fun i => ?_, ?_⟩, funext fun _ => map_intCast _ _⟩
  · rcases X.Y_entry i with h | h <;> simp [h]
  · simpa [Function.comp_def] using X.ftp_Y

end OAI.NumberTheory.Transcendence.Exponential.Transfer

/-! ## Many -/

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Arith Emb

/-- A lower bound under embedding averaging. -/
def Many (p : Option Nat.Primes) (ρ : ℝ)
    (good : (qbar →+* completedAt p) → Prop) : Prop :=
  ρ ≤ localMean qbar p (fun σ => if good ((mk p σ).cHom) then 1 else 0)

variable {p : Option Nat.Primes} {ρ : ℝ} {good : (qbar →+* completedAt p) → Prop}

lemma Many.of_forall (h : ∀ σ, good σ) : Many p 1 good := by
  simp [Many, h]

lemma Many.mono {ρ' : ℝ} {good' : (qbar →+* completedAt p) → Prop}
    (h : Many p ρ good) (hρ : ρ' ≤ ρ) (hg : ∀ σ, good σ → good' σ) : Many p ρ' good' := by
  refine (hρ.trans h).trans (localMean_mono ⟨0, fun _ => by split <;> simp⟩
    ⟨1, fun _ => by split <;> simp⟩ (fun σ => ?_))
  specialize hg ((mk p σ).cHom)
  split_ifs <;> simp_all


lemma Proportion.many (h : Proportion ρ good) : Many p ρ good := by
  obtain ⟨K, hK, S, hS, hg⟩ := h
  let f (φ : K →+* completedAt p) : ℝ := if φ ∈ S then 1 else 0
  let g (σ : K →+* closureAt p) := f (completedEquiv p σ)
  refine le_trans (b := localMean qbar p (fun σ => g (σ.comp K.val.toRingHom))) ?_ ?_
  · rw [localMean_comp, Finset.expect_eq_sum_div_card, Finset.card_univ,
      Fintype.card_congr (completedEquiv p)]
    dsimp only [g]
    rw [(completedEquiv p).sum_comp f]
    dsimp only [f]
    have hc : 0 < (Fintype.card (K →+* completedAt p) : ℝ) := by
      rw [NumberField.Embeddings.card]
      exact_mod_cast Module.finrank_pos
    rw [Finset.sum_boole, le_div_iff₀ hc]
    simpa [Nat.card_eq_fintype_card] using hS
  · refine localMean_mono ⟨0, fun _ => by dsimp [g, f]; split <;> simp⟩
      ⟨1, fun _ => by split <;> simp⟩ (fun σ => ?_)
    dsimp only [g, f]
    rw [completedEquiv_eq]
    split
    · rename_i hm
      rw [ite_eq_left (hg _ hm)]
    · split <;> simp

end OAI.NumberTheory.Transcendence.Exponential.Transfer

/-! ## Probe -/

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Dual Arith
open Real (exp)

structure Separator (X : Target) (F : ℝ) where
  n : ℕ
  pos : 0 < n
  f : (Fin n → X.Index) → ℤ
  card : (Fintype.card X.Index : ℝ) ≤ exp F
  bound (i) : |(f i : ℝ)| ≤ exp (F*n)
  distinguishes : splitDot f 0 X.Y X.Y ≠ 0

variable {X : Target} {F : ℝ}

lemma Separator.not_vanish (S : Separator X F) {θ : ℝ} (hθ : 0 ≤ θ) :
    ¬PairVanishes S.f θ (fun i => (X.Y i : qbar)) (fun i => (X.Y i : qbar)) := by
  intro h
  apply S.distinguishes
  have inj : Function.Injective (Int.castRingHom qbar) := Int.cast_injective
  apply inj
  rw [map_zero, map_splitDot]
  exact h 0 (by push_cast; positivity)


open Emb

lemma Separator.step (S : Separator X F) {a b : X.Index → qbar}
    (p : Option Nat.Primes) (ρ : ℝ) {Q θ θ' : ℝ} (hq : 0 ≤ Q) (hl : θ ≤ θ')
    (hcost : 2 * F + 4 + (affineHeight a + affineHeight b) < (θ'-θ)*(ρ*Q/2))
    (h : Many p ρ fun σ => ∃ U, Close Q (σ ∘ a) U ∧
      ∀ t : completedAt p, PairVanishes S.f θ' U ((σ ∘ b) + t • (σ ∘ a))) :
    PairVanishes S.f θ a b := by
  let good (v : Emb qbar) := v.base = p ∧ ∃ U, Close Q (v.cHom ∘ a) U ∧
    ∀ t : completedAt v.base, PairVanishes S.f θ' U ((v.cHom ∘ b) + t • (v.cHom ∘ a))
  let w (v : Emb qbar) := if good v then (1 : ℝ) else 0
  have ws (v : Emb qbar) (hv : v.base ≠ p) : w v = 0 := by simp [w, good, hv]
  have wl : light w := light_of_supported p 1 (fun _ => by unfold w; split <;> simp) ws
  have wm : ρ ≤ mean qbar w := by
    rw [mean_eq_of_supported p ws]
    simpa [w, good, Many] using h
  let P (v : Emb qbar) := Q/2 * w v
  have hP (v) : 0 ≤ P v := mul_nonneg (by positivity) (by unfold w; split <;> simp)
  have fa := Set.finite_range a
  have fb := Set.finite_range b
  refine PairVanishes.step (θ' := θ') S.pos S.card S.bound
    ((light_logsAff fa).add (light_logsAff fb)) (wl.const_mul _) hP ?_ ?_ ?_ ?_
  · intro v i
    simpa using (v.abv_le_exp_logsAff fa i).trans (Real.exp_le_exp.mpr
      (le_add_of_nonneg_right (v.logsAff_nonneg fb)))
  · intro v i
    simpa using (v.abv_le_exp_logsAff fb i).trans (Real.exp_le_exp.mpr
      (le_add_of_nonneg_left (v.logsAff_nonneg fa)))
  · rw [mean_add, mean_logsAff fa, mean_logsAff fb, mean_const_mul, ← two_mul]
    exact hcost.trans_le (mul_le_mul_of_nonneg_left
      (by rw [mul_comm ρ, mul_div_right_comm]; gcongr) (sub_nonneg.mpr hl))
  intro v hv
  have gv : good v := by by_contra hn; simp [w, hn] at hv
  obtain ⟨U, hU, hu⟩ := gv.2
  refine ⟨v.cHom ∘ a - U, ?_, ?_⟩
  · intro i
    apply (hU i).trans
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
    simp only [w, gv, ite_true, mul_one]
    nlinarith [Real.log_two_gt_d9, v.logsAff_nonneg fa, v.logsAff_nonneg fb]
  · intro t
    rw [sub_sub_cancel, smul_sub, ← add_sub_assoc, sub_eq_add_neg, ← neg_smul]
    exact (hu t).add_base _


lemma bits_le_exp {x : ℝ} (hx : 0 ≤ x) : (2:ℝ)^x ≤ exp x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  nlinarith [Real.log_two_lt_d9]

lemma exists_separator [Flat.Laws] {B d g θ : ℝ}
    (hB : 1000 ≤ B) (hX : Format X B)
    (hg : B⁻¹ ≤ g) (hg' : g ≤ 1) (hd : 1 ≤ d) (hd' : d ≤ 100 * B)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∃ S : Separator X (B^20), ∀ a b,
      Pass X B (X.cost-g) a → Pass X B (X.cost+d) b → PairVanishes S.f θ a b := by
  have hB' : 0 ≤ B := by linarith
  have H := Flat.Laws.multiplicity X hX.1 hB hX.2 hg hg' hd hd' hθ hθ' hrate
  obtain ⟨n, hn, f, hf, hd, hm⟩ := ((eventually_gt_atTop 0).and H).exists
  refine ⟨⟨n, hn, f, ?_, fun i => (hf i).trans (bits_le_exp (by positivity)), hd⟩, ?_⟩
  · apply le_trans _ (bits_le_exp (by positivity))
    rw [← Real.logb_le_iff_le_rpow (by norm_num) (by positivity), ← Nat.card_eq_fintype_card]
    exact hX.2.trans (le_self_pow₀ (by linarith) (by decide))
  · rintro _ _ ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
    exact TorusInterpolation.interpolate hm ha hb

end OAI.NumberTheory.Transcendence.Exponential.Transfer

/-! ## Endpoint -/

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Dual Arith

lemma Close.symm {ι K : Type} [NormedAddCommGroup K] {P : ℝ} {a b : ι → K} (h : Close P a b) :
    Close P b a :=
  fun i => (norm_sub_rev ..).trans_le (h i)

def cast (L : Type) [Ring L] {ι : Type} (a : ι → ℤ) : ι → L := fun i => a i

@[simp] lemma cast_map {ι K L : Type} [Ring K] [Ring L] (σ : K →+* L) (a : ι → ℤ) :
    σ ∘ cast K a = cast L a :=
  funext fun _ => map_intCast _ _

lemma height_cast {ι : Type} {Y : ι → ℤ} {H : ℝ} (h : 0 ≤ H)
    (hY : ∀ i, |(Y i : ℝ)| ≤ (2:ℝ)^H) : affineHeight (cast qbar Y) ≤ H := by
  apply affineHeight_le_of_integral h
  · intro i
    exact isIntegral_intCast _
  · intro σ i
    simpa [cast] using (hY i).trans (bits_le_exp h)

lemma height_roots {ι : Type} {x : ι → qbar} (hx : ∀ i, IsOfFinOrder (x i)) :
    affineHeight x ≤ 0 :=
  affineHeight_le_of_integral le_rfl (fun i => isIntegral_root (hx i)) <| by
    intro σ i
    simpa using (σ.toMonoidHom.isOfFinOrder (hx i)).norm_eq_one.le

lemma target_height (X : Target) : affineHeight (cast qbar X.Y) ≤ 0 :=
  height_cast le_rfl <| by
    intro i
    rcases X.Y_entry i with h | h <;> simp [h]

variable {X : Target} {F : ℝ}

lemma Separator.at_reference (S : Separator X F)
    {Y : X.Index → ℤ} {T : X.Index → ℂ} {P θ θ' : ℝ}
    (hp : 0 ≤ P) (h : Close P T (cast ℂ Y))
    (hl : θ ≤ θ')
    (hc : 2*F + 4 + affineHeight (cast qbar Y) < (θ'-θ)*(P/2))
    (hv : ∀ t : ℂ, PairVanishes S.f θ' T (cast ℂ X.Y + t • cast ℂ Y)) :
    PairVanishes S.f θ (cast qbar Y) (cast qbar X.Y) := by
  apply S.step none 1 hp hl
  · rw [one_mul]
    apply lt_of_le_of_lt _ hc
    exact add_le_add le_rfl (add_le_of_nonpos_right (target_height X))
  · apply Many.of_forall
    intro σ
    rw [cast_map, cast_map]
    exact ⟨T, h.symm, hv⟩

private lemma norm_two_padic : ‖(2 : ℂ_[2])‖ = (2:ℝ)⁻¹ := by
  have e := (norm_algebraMap' ℂ_[2] (2:ℚ_[2]))
  rw [map_ofNat] at e
  rw [e]
  simpa using Padic.norm_p (p := 2)

lemma Separator.congruence (S : Separator X F)
    {Y : X.Index → ℤ} {q : ℕ} {θ : ℝ} (hd : ∀ i, 2^q ∣ Y i - X.Y i)
    (hv : PairVanishes S.f θ (cast qbar Y) (cast qbar X.Y))
    (hθ : 0 ≤ θ) (hc : 2*F + 4 < θ*(q/2)) : False := by
  have hp : 0 ≤ (q:ℝ) := by positivity
  apply S.not_vanish (θ := 0) le_rfl
  change PairVanishes _ _ (cast qbar X.Y) (cast qbar X.Y)
  apply S.step (some ⟨2, Nat.prime_two⟩) 1 hp hθ
  · rw [sub_zero, one_mul]
    linarith [target_height X]
  apply Many.of_forall
  intro σ
  refine ⟨σ ∘ cast qbar Y, ?_, ?_⟩
  · rw [cast_map, cast_map]
    apply Close.symm
    intro i
    obtain ⟨k, hk⟩ := hd i
    change ‖(Y i : ℂ_[2]) - ↑(X.Y i)‖ ≤ _
    rw [← Int.cast_sub, hk, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, norm_mul, norm_pow,
      norm_two_padic, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
  · intro t
    simpa only [add_smul, one_smul] using (hv.map σ).smul_right (1+t)

end OAI.NumberTheory.Transcendence.Exponential.Transfer

/-! ## Directions -/

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Dual Arith MvPolynomial

variable {I : Type} [Finite I] {n : ℕ} {f : (Fin n → I) → ℤ} {θ : ℝ}
  {a : I → qbar} {K : Type} [Field K]

lemma extend_dir (σ : qbar →+* K) {ι : Type} (p : I → MvPolynomial ι qbar)
    (h : ∀ x, (∀ j, IsOfFinOrder (x j)) → PairVanishes f θ a (eval x ∘ p)) (y : ι → K) :
    PairVanishes f θ (σ ∘ a) (eval₂Hom σ y ∘ p) := by
  let S := {v | PairVanishes f θ (σ ∘ a) v}
  have hz : _ ∈ zcl S := mem_zcl_of_map_grid σ p _ (fun _ => infinite_roots qbar)
    (fun x hx => (h x hx).map σ) y
  exact PairVanishes.of_zcl_right hz (fun _ hv => hv)

lemma extend_line (σ : qbar →+* K) {Y Z : I → ℤ}
    (h : ∀ z : qbar, IsOfFinOrder z →
      PairVanishes f θ a (cast qbar Y + z • cast qbar Z)) (t : K) :
    PairVanishes f θ (σ ∘ a) (cast K Y + t • cast K Z) := by
  let p (i) : MvPolynomial Unit qbar := C (Y i : qbar) + X () * C (Z i : qbar)
  have hr : ∀ x, (∀ j, IsOfFinOrder (x j)) → PairVanishes f θ a (eval x ∘ p) := by
    intro x hx
    simpa [p, Function.comp_def, Pi.add_def, Pi.smul_def, cast] using h _ (hx ())
  have eval : (eval₂Hom σ (fun _ => t) ∘ p) = cast K Y + t • cast K Z := by
    funext i
    simp only [Function.comp_apply, p, map_add, map_mul, map_intCast]
    simp [cast]
  rw [← eval]
  exact extend_dir σ p hr _

lemma extend_all (σ : qbar →+* K)
    (h : ∀ v, (∀ i, IsOfFinOrder (v i)) → PairVanishes f θ a v)
    (b : I → K) : PairVanishes f θ (σ ∘ a) b := by
  simpa [Function.comp_def] using extend_dir σ X
    (fun x hx => by simpa [Function.comp_def] using h x hx) b

end OAI.NumberTheory.Transcendence.Exponential.Transfer
