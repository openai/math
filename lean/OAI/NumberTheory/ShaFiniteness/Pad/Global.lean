module

public import OAI.NumberTheory.ShaFiniteness.Pad.Discr
public import OAI.NumberTheory.ShaFiniteness.Pad.Extension
public import OAI.NumberTheory.ShaFiniteness.Pad.Join
import OAI.NumberTheory.ShaFiniteness.Green.Embeddings

/-!
# Global bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} [NumberField K] [NumberField L]

open scoped BigOperators


lemma localDiffAt_equiv (f : K ≃+* L) (v : FinEmb L p) :
    localDiffAt (v.comp f.toRingHom) = localDiffAt v := by
  let σ : FinEmb L p ≃ FinEmb K p :=
    { toFun := fun w => w.comp f.toRingHom
      invFun := fun w => w.comp f.symm.toRingHom
      left_inv := fun w => RingHom.ext fun _ => congrArg w (f.apply_symm_apply _)
      right_inv := fun w => RingHom.ext fun _ => congrArg w (f.symm_apply_apply _) }
  simp only [localDiffAt, finsum_eq_sum_of_fintype]
  symm
  refine Fintype.sum_equiv σ _ _ (fun w => ?_)
  unfold padContact
  rw [← (RingOfIntegers.mapRingEquiv f).toEquiv.iSup_comp (g := fun x : 𝓞 L => ‖v x - w x‖)]
  rfl

lemma localDiff_map (K : Amb) [NumberField K] (g : AutC) (e : Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e = localDiff K (g.trans e) :=
  (localDiffAt_equiv (K.equivMap _).toRingEquiv (padRes _ e)).symm


lemma rdLog_equiv {F G : Type} [Field F] [Field G] [NumberField F] [NumberField G]
    (f : F ≃+* G) : rdLog F = rdLog G := by
  let g : F ≃ₐ[ℚ] G := { f with commutes' := by simp }
  rw [rdLog, rdLog, NumberField.discr_eq_discr_of_algEquiv F g, g.toLinearEquiv.finrank_eq]

lemma rdLog_map (K : Amb) [NumberField K] (g : AutC) :
    rdLog (K.map g.toRingHom.toRatAlgHom) = rdLog K :=
  (rdLog_equiv (K.equivMap _).toRingEquiv).symm

lemma localDiff_congr (h : K = L) (e : Pad p) : localDiff K e = localDiff L e := by subst L; rfl

omit [NumberField K] in
lemma map_of_normal [hN : Normal ℚ K] (g : AutC) :
    K.map g.toRingHom.toRatAlgHom = K :=
  (K.fieldRange_val ▸ AlgHom.map_fieldRange K.val _).trans (@AlgHom.fieldRange_of_normal _ _ _ _ _ _ hN _)

lemma localDiff_galois (K : Amb) [NumberField K] [IsGalois ℚ K] (e : Pad p) :
    localDiff K e = diffLog K p := by
  rw [diffLog_avg, ← Fintype.expect_const (ι := FinEmb K p) (localDiff K e)]
  refine Finset.expect_congr rfl (fun w _ => ?_)
  obtain ⟨e',rfl⟩ := padRes_surjective K p w
  let g := e'.trans e.symm
  rw [← localDiff_congr (map_of_normal g) e, localDiff_map, show g.trans e = e' from
    RingEquiv.ext (fun _ => e.apply_symm_apply _)]
  rfl


lemma diffLog_avg_up (p : Nat.Primes) (i : K →+* L) :
    diffLog K p = 𝔼 w : FinEmb L p, localDiffAt (w.comp i) :=
  (diffLog_avg ..).trans (expect_embeddings_restrict ..).symm

lemma diffLog_sup (K L : Amb) [NumberField K] [NumberField L] (p : Nat.Primes) :
    diffLog ↥(K ⊔ L) p ≤ diffLog K p + diffLog L p := by
  rw [diffLog_avg, diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_left).toRingHom,
    diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_right).toRingHom,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro w _
  obtain ⟨e,rfl⟩ := padRes_surjective _ _ w
  exact localDiff_sup K L e

lemma diffLog_le {c : ℝ} (h : ∀ e : Pad p, localDiff K e ≤ localDiff L e + c) :
    diffLog K p ≤ diffLog L p + c := by
  rw [diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_left).toRingHom,
    diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_right).toRingHom,
    ← Fintype.expect_const (ι := FinEmb ↥(K ⊔ L) p) c, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro w _
  obtain ⟨e,rfl⟩ := padRes_surjective _ _ w
  exact h e


lemma rdLog_sup (K L : Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K ⊔ L) ≤ rdLog K + rdLog L := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram ↥(K ⊔ L)).and
    ((cofinite_unram K).and (cofinite_unram L)))
  rw [rdLog_sum s (fun p hp => (hs p hp).1), rdLog_sum s (fun p hp => (hs p hp).2.1),
    rdLog_sum s (fun p hp => (hs p hp).2.2), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => diffLog_sup ..)

lemma rdLog_le (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e + c p)
    (hout : ∀ p ∉ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    rdLog L ≤ rdLog K + ∑ p ∈ S, c p := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram L).and (cofinite_unram K))
  classical
  have h (p) (hp : p ∉ s ∪ S) := hs p (fun h => hp (Finset.mem_union_left _ h))
  rw [rdLog_sum _ (fun p hp => (h p hp).1), rdLog_sum _ (fun p hp => (h p hp).2)]
  have hh : ∑ p ∈ s ∪ S, (if p ∈ S then c p else 0) = ∑ p ∈ S, c p := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
  rw [← hh, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _ => diffLog_le (fun e => ?_))
  split
  · exact hin p ‹_› e
  · rw [add_zero]; exact hout p ‹_› e

end OAI.NumberTheory.ShaFiniteness.Ram

namespace OAI.NumberTheory.ShaFiniteness

theorem pads : Pads where
  uniformizer K _ _ e := by
    obtain ⟨x,hx⟩ := Ram.exists_uniform K e
    exact ⟨x, Ram.rad_pos.trans_eq hx.norm.symm, hx.norm.trans_lt Ram.rad_lt,
      fun y hy => (Ram.le_rad (Ram.le_loc y.property) hy).trans_eq hx.norm.symm⟩
  residue := Ram.residue
  localDiff_nonneg _ _ _ _ := Ram.diff_nonneg ..
  localDiff_le h := Ram.localDiff_mono (fun g => h _ g.property)
  localDiff_eq := Ram.diff_zero_iff
  localDiff_sup _ _ _ _ _ _ := Ram.localDiff_sup ..
  localDiff_extension := Ram.extension
  localDiff_map _ _ _ _ _ := Ram.localDiff_map ..
  localDiff_galois _ _ _ _ _ := Ram.localDiff_galois ..
  unram_iff := Ram.unram_iff
  rdLog_sup := Ram.rdLog_sup
  rdLog_le := Ram.rdLog_le
  rdLog_map := Ram.rdLog_map

end OAI.NumberTheory.ShaFiniteness
