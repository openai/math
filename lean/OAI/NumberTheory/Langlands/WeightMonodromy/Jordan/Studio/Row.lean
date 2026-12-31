module

import OAI.ArithmeticGeometry.Langlands.Packing
public import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Tape
public import OAI.NumberTheory.Langlands.Trace
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Kernel

/-!
# Tapes from normalized rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

open ArithmeticGeometry.Langlands

set_option autoImplicit false


variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}
  {v : FinPlace F} {z : FinPlace E} {τ : PEmbedding p z.Comp}
  {R : Rows (AbsGal F) z.Comp} {γ : E}

theorem tape_of_rows (sx : X.Simple) (hx : X.FinitelyRamified)
    (nrm : R.Normalized (Chorus.single X) τ γ) (hv : v.p.val ≠ p) :
    Nonempty (Tape v (pEmbeddingRes ⟨z,τ⟩) X γ) := by
  have cp : (resChar z.Comp).val.Coprime v.p.val := by
    rw [PEmbedding.nonempty_iff.mp ⟨τ⟩]
    exact (Nat.coprime_primes Fact.out v.p.property).mpr hv.symm
  have fades : Fades v.p.val R.kernel := {
    anti := R.antitone_kernel
    normal := fun n ↦ inferInstance
    index := R.index_kernel
    isolated := fun _ _ ↦ Rows.isolated_kernel cp
    finitely := hx.mono fun u hu n x ix ↦ R.ker_act_le n (MonoidHom.mem_ker.mpr
      ((nrm.unramifiedAt (Chorus.full_single sx) u).mpr (fun _ ↦ hu) x ix))
  }
  obtain ⟨c,hc⟩ := Codec.exists_codec _ z.toPlace.denseRange
  let := τ.val.toAlgebra
  exact ⟨{
    K := z.Comp
    rows := R
    iso := nrm.iso_single
    c := c
    over := by rw [hc]; rfl
    norm := fun x ↦ by rw [hc,pEmbeddingRes_apply,τ.2.norm_map_of_map_zero (map_zero _)]
    coeff := fun g ↦ (nrm.coeff g).trans (by rw [Chorus.char_single])
    u := R.kernel
    fades := fades
    close := fun _ _ h he ↦ Rows.congr_iff.mp (by
      simpa using (Rows.mem_kernel.mp he).mul_right h)
  }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
