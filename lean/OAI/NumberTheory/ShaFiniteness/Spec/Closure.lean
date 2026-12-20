module

public import OAI.NumberTheory.ShaFiniteness.Spec.Theta
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Normal closure of the whole request list
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits Ram Real IntermediateField
attribute [local instance] pads

variable {ι : Type} [Finite ι]
  (F : Amb) [NumberField F] (L : ι → Amb) [∀ i, NumberField (L i)]

def batch : Amb := hull (F ⊔ ⨆ i, L i)

instance : NumberField (batch F L) := by unfold batch; infer_instance
instance : IsGalois ℚ (batch F L) := by unfold batch; infer_instance

omit [Finite ι] [NumberField F] [∀ i, NumberField (L i)] in
lemma base_le : F ≤ batch F L := le_sup_left.trans (le_hull _)

omit [Finite ι] [NumberField F] [∀ i, NumberField (L i)] in
lemma batch_le (i) : L i ≤ batch F L :=
  (le_iSup L i).trans (le_sup_right.trans (le_hull _))

variable {q : Nat.Primes}

lemma batch_bound {r : ℝ} (hF : ∀ e : Pad q, localDiff F e ≤ r)
    (h : ∀ i (e : Pad q), localDiff (L i) e ≤ r) :
    diffLog (batch F L) q ≤ 2*r := by
  let e : Pad q := Classical.ofNonempty
  rw [← localDiff_galois _ e]
  have hr := (diff_nonneg ..).trans (hF e)
  by_contra! hbad
  obtain ⟨g,_,hg,hmax⟩ := last_break ((mul_nonneg (by norm_num) hr).trans_lt hbad).ne'
  apply hg
  rw [batch, fixes_hull_iff]
  intro z
  have aux (K : Amb) [NumberField K] (hK : K ≤ batch F L)
      (hk : ∀ d : Pad q, localDiff K d ≤ r) : Fixes (z⁻¹ * g * z) K := by
    have le : K.map z.toRingHom.toRatAlgHom ≤ batch F L := by
      rintro _ ⟨x,hx,rfl⟩
      exact map_mem_galois _ z (hK hx)
    have fix : Fixes g (K.map z.toRingHom.toRatAlgHom) := by
      by_contra nf
      have cost := hmax _ le nf
      rw [localDiff_map] at cost
      exact hbad.not_ge (cost.trans (by gcongr; exact hk _))
    exact fixes_conj.mpr fun x hx => fix _ ⟨x,hx,rfl⟩
  refine fixes_sup.mpr ⟨aux F (base_le ..) hF, fixes_iff_le.mpr (iSup_le fun i => ?_)⟩
  exact fixes_iff_le.mp (aux (L i) (batch_le ..) (h i))

lemma batch_unram (hF : Unram F q) (h : ∀ i, Unram (L i) q) :
    Unram (batch F L) q := by
  have b := batch_bound F L (fun e => (Pads.unram_iff.mp hF e).le)
    (fun i e => (Pads.unram_iff.mp (h i) e).le)
  rw [mul_zero] at b
  exact Pads.unram_iff.mpr fun e =>
    ((localDiff_galois _ e).le.trans b).antisymm (diff_nonneg ..)

end OAI.NumberTheory.ShaFiniteness.Spec
