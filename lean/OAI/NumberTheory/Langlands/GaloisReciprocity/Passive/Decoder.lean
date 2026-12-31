module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Blade

/-!
# Reading payload through a code

Compose the marked `ι`-tuple with any additive map from tuples to
register maps. Decoder into lattice-shears; the `match_swing` lemma
exploits a packet matching through a specified bracket depth.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open ArithmeticGeometry.Langlands
open Digit

variable {p : ℕ} [Fact p.Prime] {ι : Type} {T : ℝ} {m : ℕ}

/-- Agreement modulo word length `m` and bracket depth `q`. -/
def Match (T : ℝ) (m : ℕ) (b : ι → AinfC p) (a : ι → ℤ_[p]) (q : ℚ) : Prop :=
  ∀ i, ∃ y, (p : AinfC p)^m ∣ b i - den p T m * algebraMap _ _ (a i) - boxBracket p q * y

lemma match_zero {b : ι → AinfC p} {q : ℚ} (h : ∀ i, boxBracket p q ∣ b i) :
    Match T m b 0 q := by
  intro i
  obtain ⟨y,hy⟩ := h i
  exact ⟨y, by rw [hy, Pi.zero_apply, map_zero, mul_zero, sub_zero, sub_self]; exact dvd_zero _⟩

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

variable [Fintype ι] [DecidableEq ι]
    (F : (ι → ZMod (p^m)) →+ (D →+ E))

/-- Read the lattice shear. -/
def decode (b : ι → AinfC p) : DA p D →ₗ[AinfC p] DA p E :=
  ∑ i, b i • DA.map p (F (Pi.single i 1))

lemma loc_decode (b : ι → AinfC p) (v) :
    locMap (decode F b) v = ∑ i, b i • DA.loc p (F (Pi.single i 1)) v := by
  simp only [decode, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, DA.loc]

omit [Fintype ι] [DecidableEq ι] in
lemma padic_smul (hE : ∀ x : E, (p^m) • x = 0) (a : ℤ_[p]) (x : DLoc p E) :
    (PadicInt.toZModPow m a).val • x = algebraMap _ (AinfC p) a • x := by
  have h : (p : ℤ_[p])^m ∣ ((PadicInt.toZModPow m a).val : ℤ_[p]) - a := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, ZMod.natCast_zmod_val, sub_self]
  have h' := map_dvd (algebraMap _ (AinfC p)) h
  rw [map_pow, map_natCast, map_sub, map_natCast] at h'
  rw [← loc_smul_congr hE h', Nat.cast_smul_eq_nsmul]

lemma loc_padics (hE : ∀ x : E, (p^m) • x = 0) (a : ι → ℤ_[p]) (v) :
    DA.loc p (F (fun i => PadicInt.toZModPow m (a i))) v =
      ∑ i, algebraMap _ (AinfC p) (a i) • DA.loc p (F (Pi.single i 1)) v := by
  let L : (D →+ E) →+ DLoc p E := {
    toFun := fun f => DA.loc p f v
    map_zero' := by rw [DA.loc_zero]; rfl
    map_add' := fun _ _ => by rw [DA.loc_add]; rfl }
  change L (F _) = _
  rw [← Finset.univ_sum_single (fun i => PadicInt.toZModPow m (a i)), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (c : ZMod (p^m)) :
      (Pi.single i c : ι → ZMod (p^m)) = c.val • Pi.single i 1 := by
    ext j
    by_cases e : j = i
    · subst j
      simp only [Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
    · rw [Pi.single_eq_of_ne e, Pi.smul_apply, Pi.single_eq_of_ne e, smul_zero]
  rw [h, map_nsmul, map_nsmul, padic_smul hE]
  rfl

variable {a : ι → ℤ_[p]} {b : ι → AinfC p} {q : ℚ}

lemma match_loc (hE : ∀ x : E, (p^m) • x = 0)
    (hm : Match T m b a q) (hq : 0 ≤ q) {v : DLoc p D} (hv : v ∈ std p _) :
    locMap (decode F b) v -
      DA.loc p (F (fun i => PadicInt.toZModPow m (a i))) (denMap p T m D v)
      ∈ qshift q (std p _) := by
  rw [loc_decode, denMap_apply, map_smul, loc_padics F hE, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨y,hy⟩ := hm i
  rw [← mul_smul, ← sub_smul, loc_smul_congr hE hy, mul_smul,
    ← qmul_of_nonneg hq]
  exact ⟨_, Submodule.smul_mem _ _ (map_std_le _ ⟨_,hv,rfl⟩), rfl⟩

/-- Read exactly on a strip. -/
lemma match_swing (hE : ∀ x : E, (p^m) • x = 0)
    (hm : Match T m b a q) (hq : 0 ≤ q)
    {t : ℝ} (ht : 0 ≤ t) (ht' : p * t ≤ q * logP p)
    (σ : D × E →+ D × E)
    (hσ : ∀ x y, σ (x,y) = (x,y - F (fun i => PadicInt.toZModPow m (a i)) x)) :
    Set.EqOn (swing T m (decode F b) t)
      (project σ (direct (denShell p T m D) (delta t (physical p E).std))) (slit p) := by
  intro u hu
  apply map_blade _ _ _ _ _ _ hσ
  intro v hv
  have h : t * Real.exp (-u) ≤ q * logP p := by
    apply le_trans _ ht'
    rw [mul_comm (p:ℝ)]
    apply mul_le_mul_of_nonneg_left _ ht
    rw [← Real.le_log_iff_exp_le (by exact_mod_cast (Fact.out : p.Prime).pos)]
    exact neg_le.mpr hu.1.le
  exact qshift_le_shift h (match_loc F hE hm hq (padded_le_std _ _ _ _ _ hv))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
