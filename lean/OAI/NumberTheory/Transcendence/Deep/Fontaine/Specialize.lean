module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar
public import OAI.NumberTheory.Transcendence.Arith.Local.Cut
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Blocks

/-!
# Specializing short integral jets to the valuation ring

For L ≤ p, a Galois-equivariant specialization from the subring
`BD.jetInt p L` of elements integral through length L, to the valuation
ring truncated at L/p. This is induced from θφ⁻¹ on Ainf. We control
valuation on filtration elements and get exact valuation of t. Unramified
scalars specialize through geometric Frobenius.

For use in §J of paper 1.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

namespace PD

variable {R : Type*} [CommRing R] [FontaineBase p R]

/-- Through length p the integral thickening is simply a quotient of Ainf. -/
lemma short_surj {L : ℕ∞} (h : L ≤ p) :
    Function.Surjective (of L ⊤ (p:=p) (R:=R)) := by
  apply (Ainf.whole p R).surj _ (by rw [map_natCast]; exact whole p R L ⊤)
  intro y
  obtain ⟨a,ha⟩ := block_surj h (proj 1 y)
  obtain ⟨x,rfl⟩ := Ainf.shift₀_surj a
  rw [block_shift] at ha
  have hh : proj 1 (y - of L ⊤ x) = 0 := by
    rw [map_sub, sub_eq_zero, proj, lower_of]; exact ha.symm
  exact ⟨x,by simpa using (proj_zero _).mp hh⟩

lemma of_ker_fin (e : Cyclo p R) (L : ℕ) (x : Ainf p R) :
    of L ⊤ x = 0 ↔ Ainf.ξ e ^ L ∣ x := by
  rw [← of_mem_top e le_rfl, fil_bot le_rfl, Ideal.mem_bot]

end PD

local notation "O" => integers ℂ_[p]

namespace Ainf

/-- Specialization through inverse Frobenius. -/
def specialize : Ainf p O →+* O :=
  (full (PA.whole_int p ℂ_[p])).comp φ.symm.toRingHom

lemma specialize_φ (x : Ainf p O) :
    specialize (φ x) = full (PA.whole_int p ℂ_[p]) x := by
  change full _ (φ.symm (φ x)) = _
  rw [RingEquiv.symm_apply_apply]

private lemma reflect {x y : O} (h : PadicFinish.of p O x = PadicFinish.of p O y) :
    x = y := by
  simpa only [PadicFinish.un_of] using congrArg (PadicFinish.un (PA.whole_int p ℂ_[p])) h

lemma specialize_ε (e : Cyclo p O) (i : ℕ) :
    specialize (ε e i) = e.z (i+1) := by
  rw [← ε_next e i, ← φ_ε, specialize_φ]
  apply reflect
  rw [of_full, θ_ε]

lemma specialize_map (f : O →+* O) (x) :
    specialize (map p f x) = f (specialize x) := by
  obtain ⟨y,rfl⟩ := φ.surjective x
  rw [← φ_map, specialize_φ, specialize_φ]
  exact full_map _ _ _ _

lemma norm_specialize_ξ (e : Cyclo p O) :
    ‖specialize (ξ e)‖ ≤ Cut.r p (1 / p) := by
  have he : specialize (φ (ξ e)) = 0 := by
    rw [specialize_φ]
    apply reflect
    rw [of_full, θ_ξ, map_zero]
  have h := map_dvd specialize (φ_mod (ξ e))
  rw [map_natCast, map_sub, he, map_pow, zero_sub, dvd_neg] at h
  obtain ⟨a,ha⟩ := h
  have hp : ‖(p : O)‖ = (p : ℝ)⁻¹ := by
    change ‖((p : O) : ℂ_[p])‖ = _
    change ‖algebraMap O ℂ_[p] p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (Cut.r_pos p _).le (Fact.out : p.Prime).ne_zero,
    Cut.r_pow, mul_div_cancel₀ _ (Cut.p_pos p).ne', Cut.r_one,
    ← norm_pow, ha, ← hp]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) a.property)

lemma norm_specialize (e : Cyclo p O) {i : ℕ} {x} (hx : ξ e ^ i ∣ x) :
    ‖specialize x‖ ≤ Cut.r p (i / (p : ℝ)) := by
  obtain ⟨y,rfl⟩ := hx
  rw [map_mul, map_pow, norm_mul, norm_pow, ← mul_one_div (i : ℝ), ← Cut.r_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (specialize y).property).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_specialize_ξ e) _)

lemma specialize_unram {g : GQp p} (hg : IsGeoFrob g p)
    (f : integers (unram p) →+* O) (x) :
    specialize (scalar p f x) = f (g • x) := by
  let σ := MulSemiringAction.toRingHom (GQp p) (integers (unram p)) g⁻¹
  have h (a) : (p : O) ∣ f a ^ p - (f.comp σ) a := by
    rw [RingHom.comp_apply, ← map_pow, ← map_sub, ← map_natCast f]
    exact map_dvd f (dvd_sub_comm.mp (hg.dvd_unram a))
  have e : φ (scalar p f (g • x)) = scalar p f x := by
    rw [φ_scalar p h, ← scalar_pre]
    exact congrArg _ (inv_smul_smul g x)
  rw [← e, specialize_φ]
  apply reflect
  rw [of_full, θ_scalar]

end Ainf

variable {L : ℕ}

namespace PD

variable (h : L ≤ p)

include h in
private lemma spec_ex :
    ∃ f : PD p O L ⊤ →+* Cut p L, ∀ x, f (of L ⊤ x) = Cut.mk L (Ainf.specialize x) := by
  obtain ⟨e⟩ : Nonempty (Cyclo p O) := FontaineBase.cyclo
  have ker : RingHom.ker (of L ⊤ (p:=p)) ≤ RingHom.ker ((Cut.mk L).comp Ainf.specialize) := by
    intro x hx
    rw [RingHom.mem_ker, of_ker_fin e] at hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Cut.mk_eq_zero]
    exact Ainf.norm_specialize e hx
  exact ⟨_,RingHom.liftOfSurjective_comp_apply (of L ⊤)
    (short_surj (by exact_mod_cast h)) ⟨_,ker⟩⟩

def specialize : PD p O L ⊤ →+* Cut p L := (spec_ex h).choose

lemma specialize_of (x) : specialize h (of L ⊤ x) = Cut.mk L (Ainf.specialize x) :=
  (spec_ex h).choose_spec x

lemma specialize_act (g : GQp p) (x) :
    specialize h (map p L ⊤ (galInt g) x) = Cut.act g (specialize h x) := by
  obtain ⟨a,rfl⟩ := short_surj (by exact_mod_cast h) x
  rw [map_of, specialize_of, specialize_of, Ainf.specialize_map, Cut.act_mk, galInt_apply]

lemma specialize_fil {i : ℕ} (hi : i ≤ L) {x} (hx : x ∈ fil p O L ⊤ i) :
    i / (p : ℝ) ≤ (specialize h x).val := by
  obtain ⟨a,rfl⟩ := short_surj (by exact_mod_cast h) x
  obtain ⟨e⟩ : Nonempty (Cyclo p O) := FontaineBase.cyclo
  rw [of_mem_top e (by exact_mod_cast hi)] at hx
  rw [specialize_of, Cut.val_mk_ge]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi) (Cut.p_pos p).le,
    Ainf.norm_specialize e hx⟩

lemma specialize_unram {g : GQp p} (hg : IsGeoFrob g p)
    (f : integers (unram p) →+* O) (x) :
    specialize h (scalar p L ⊤ f x) = Cut.mk L (f (g • x)) := by
  rw [scalar_eq, specialize_of, Ainf.specialize_unram hg]

private lemma val_same {r : ℝ} {x y : Cut p L}
    (hlt : r < (x-y).val)
    (hy : y.val = r) :
    x.val = r := by
  apply le_antisymm
  · by_contra! he
    have he' := (lt_min he (by rwa [Cut.val_neg] : r < (-(x-y)).val)).trans_le (Cut.val_add _ _)
    rw [← sub_eq_add_neg, sub_sub_cancel, hy] at he'
    exact lt_irrefl _ he'
  · simpa using Cut.val_add_ge hlt.le hy.ge

lemma specialize_t (hp : 2 < p) (hL : 2 ≤ L) (e : Cyclo p O) :
    (specialize h (t L ⊤ e)).val = 1 / ((p : ℝ) - 1) := by
  have hp' : 2 < (p : ℝ) := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) - 1 := sub_pos.mpr (Cut.one_lt_p p)
  have hi : 1 / ((p : ℝ) - 1) < 2 / (p : ℝ) :=
    (div_lt_div_iff₀ hp1 (Cut.p_pos p)).mpr (by linarith)
  have hd := specialize_fil h hL (t_first L ⊤ e)
  rw [Ainf.ξ_mul, map_sub (specialize h), specialize_of, map_sub, map_one,
    Ainf.specialize_ε, Nat.cast_ofNat] at hd
  refine val_same (hi.trans_le hd) (Cut.val_of_mk
    (hi.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hL) (Cut.p_pos p).le)) ?_)
  apply pow_left_inj₀ (norm_nonneg _) (Cut.r_pos p _).le (show p-1 ≠ 0 by omega) |>.mp
  rw [Cut.r_pow, Nat.cast_sub (by omega), Nat.cast_one, mul_one_div_cancel hp1.ne',
    Cut.r_one, ← Padic.norm_p]
  exact e.norm_first

end PD

namespace BD

variable (h : L ≤ p)

/-- Short-jet specialization. -/
def specialize : jetInt p L →+* Cut p L :=
  (PD.specialize h).comp (jet L)

lemma specialize_def (x) : specialize h x = PD.specialize h (jet L x) := by rfl

lemma specialize_act (g : GQp p) {x y : jetInt p L} (hy : act g x = y) :
    specialize h y = Cut.act g (specialize h x) := by
  rw [specialize_def, specialize_def, ← PD.specialize_act, jet_act g hy]

lemma specialize_fil {i : ℕ} (hi : i ≤ L) {x : jetInt p L} (hx : (x : BD p) ∈ fil p i) :
    i / (p : ℝ) ≤ (specialize h x).val :=
  PD.specialize_fil h hi (jet_fil hx)

lemma specialize_t (hp : 2 < p) (hL : 2 ≤ L) (e : Cyclo p O) :
    (specialize h ⟨_,jetInt_t e⟩).val = 1 / ((p : ℝ) - 1) := by
  rw [specialize_def, jet_t, PD.specialize_t h hp hL]

lemma specialize_unram {g : GQp p} (hg : IsGeoFrob g p) (a : integers (unram p)) :
    specialize h ⟨_,jetInt_unram L a⟩ = Cut.mk L
      (algebraMap (integers (unram p)) O (g • a)) := by
  rw [specialize_def, jet_unram, PD.specialize_unram h hg]

end BD

end
end OAI.NumberTheory.Transcendence.Deep
