module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Manifest
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Kernel
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Score
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.LFieldLocal
import OAI.NumberTheory.Langlands.LFieldFrobenius

/-!
# Vault: fine fields for a row system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

open _root_.Filter

namespace Core

variable {p : ℕ} [Fact p.Prime] (c : Core p)

/-- Located fields for row congruences. -/
def vault (n : ℕ) : GField := GField.fixed (c.R.kernel n) inferInstance

lemma vault_U (n) : (c.vault n).U = c.R.kernel n :=
  GField.U_fixed ..

lemma vault_mono : Monotone c.vault := by
  intro a b h
  rw [← GField.toLField_le, ← LField.U_le, vault_U, vault_U]
  exact c.R.antitone_kernel h

lemma vault_degree : ∃ D : ℕ, ∀ n, (c.vault n).d ≤ D ^ n := by
  simpa only [← LField.index_U, vault_U] using c.R.index_kernel

lemma vault_unram (n : ℕ) {v : FinPlace ℚ} (hv : c.rep.UnramifiedAt v) :
    v.Unram (c.vault n) := by
  rw [GField.unram_iff]
  intro g hg
  rw [GField.proj_eq_one, vault_U]
  apply c.R.ker_act_le n
  change _ ∈ c.R.rep.ρ.ker
  rw [← FRep.ker_map c.j c.R.rep]
  exact hv g hg

lemma vault_bad (hf : c.rep.FinitelyRamified) :
    ∃ bad : Finset Nat.Primes, ∀ n q, q ∉ bad → (FinPlace.ratEquiv.symm q).Unram (c.vault n) := by
  have hs : Set.Finite {v | ¬ c.rep.UnramifiedAt v} := hf
  refine ⟨(hs.image FinPlace.ratEquiv).toFinset, fun n q hq => c.vault_unram n ?_⟩
  by_contra h
  exact hq ((Set.Finite.mem_toFinset _).mpr ⟨_,h,Equiv.apply_symm_apply _ _⟩)

lemma vault_congr {n : ℕ} {x y} (h : (c.vault n).proj x = (c.vault n).proj y) :
    c.R.Congr n x y := by
  rw [Rows.congr_iff_kernel, ← vault_U, ← GField.proj_eq_one, map_mul, map_inv, h, inv_mul_cancel]

lemma vault_aligned {x y} (h : (c.vault 1).proj x = (c.vault 1).proj y) :
    c.Aligned x y := by
  intro i
  have he := congrFun (c.vault_congr h).row (c.idx i)
  rw [Word.redVec_apply, Word.redVec_apply] at he
  have he' : Word.red 1 (c.mark x i).val = Word.red 1 (c.mark y i).val := he
  rw [Word.red_val, Word.red_val, Word.mk_eq_iff_dvd, pow_one, c.resChar_eq] at he'
  exact he'

end Core

lemma Match.proj {K : GField} {x q} (h : Match K x q) :
    ∃ σ, K.proj x = K.proj (σ * (FinPlace.ratEquiv.symm q).aFrob * σ⁻¹) := by
  obtain ⟨hu,v,hp,hx⟩ := h
  have restrict (f : ℚ →+* K) : v.restrict f = FinPlace.ratEquiv.symm q :=
    FinPlace.p_injective (by rw [FinPlace.p_restrict, hp, FinPlace.p_ratEquiv_symm])
  have le : LField.of (ClosureHom.id ℚ) ≤ K.toLField := by
    rw [← LField.U_le, LField.U_of]
    exact fun σ _ => ⟨σ, ClosureHom.id_galMap_apply _⟩
  obtain ⟨-,σ,e⟩ := v.frobenius_label le (hu v (restrict _))
    ⟨x, by rw [ClosureHom.id_galMap_apply, hx]⟩ _ (restrict _)
  rw [ClosureHom.id_galMap_apply] at e
  exact ⟨σ, hx.trans e.symm⟩

theorem Core.ofKey {p : ℕ} [Fact p.Prime] (c : Core p) {K : GField} {b : ℕ}
    (h : c.vault b ≤ K) : c.OfKey (c.vault 1) K b := by
  refine ⟨c.vault_aligned, ?_⟩
  intro x q hm
  obtain ⟨σ,e⟩ := hm.proj
  apply_fun GField.res h at e
  simp only [GField.res_proj] at e
  have e' := (c.vault_congr e).coeff
  rw [c.R.coeff_comm _ σ⁻¹, inv_mul_cancel_left] at e'
  rw [← Word.red_val, ← Word.red_val]
  exact e'

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
