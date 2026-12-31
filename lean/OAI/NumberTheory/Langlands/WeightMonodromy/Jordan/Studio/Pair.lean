module

import OAI.NumberTheory.Langlands.GeoDescent
import OAI.NumberTheory.Langlands.FRep.Basic

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Row
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.WDSize
public import OAI.NumberTheory.Langlands.SeparateNorm

/-!
# Choose two norms and normalize common traces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open _root_.Filter _root_.NumberField

variable {F : Type} [Field F] [NumberField F]
  {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar p') (AbsGal F)}
  {ι : AlgClosure ℚ →+* QpBar p} {ι' : AlgClosure ℚ →+* QpBar p'}
  {D : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
  {v : FinPlace F}

def Pair (β : ℝ) (v : FinPlace F) {E : Type} [Field E] [NumberField E]
    (X : FRep (QpBar p) (AbsGal F)) (Y : FRep (QpBar p') (AbsGal F))
    (j : E →+* QpBar p) (j' : E →+* QpBar p') : Prop :=
  (∃ x, ‖j x‖ ≠ ‖j' x‖) ∧
  ∃ γ, Nonempty (Tape v j X γ) ∧ Nonempty (Tape v j' Y γ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ Samples β C (fun g t ↦ Credit j X γ g t ∧ Credit j' Y γ g t)

set_option backward.isDefEq.respectTransparency.types false in
private theorem paid (hb : X.IntegralBound ι D β)
    (ht : X.SameTrace ι Y ι') {i : AlgClosure ℚ →+* QpBar p'}
    (fixD : ∀ x ∈ D, i x = ι' x)
    {E : LField} (le : D ≤ E.subfield)
    {z z' : FinPlace E} {τ : PEmbedding p z.Comp} {τ' : PEmbedding p' z'.Comp}
    (e : pEmbeddingRes ⟨z,τ⟩ = ι.comp E.emb)
    (e' : pEmbeddingRes ⟨z',τ'⟩ = i.comp E.emb)
    {R : Rows (AbsGal F) z.Comp} {R' : Rows (AbsGal F) z'.Comp} {γ : E}
    (away : IntegralAway {z,z'} γ)
    (nrm : R.Normalized (Chorus.single X) τ γ)
    (nrm' : R'.Normalized (Chorus.single Y) τ' γ) :
    ∃ C : ℝ, 0 ≤ C ∧ Samples β C (fun g t ↦ Credit (pEmbeddingRes ⟨z,τ⟩) X γ g t ∧
      Credit (pEmbeddingRes ⟨z',τ'⟩) Y γ g t) := by
  obtain ⟨B,b,h⟩ := hb.bound
  refine ⟨house γ * B,mul_nonneg (house_nonneg _) b,?_⟩
  filter_upwards [h,ht] with u hu hu' g
  obtain ⟨x,xd,tr,int,norm⟩ := hu
  obtain ⟨t,rfl⟩ := LField.mem_subfield.mp (le xd)
  obtain ⟨x',hx',tr'⟩ := hu'
  rw [ι.injective (hx'.symm.trans tr), ← fixD _ xd] at tr'
  have tx : X.char u.aFrob = pEmbeddingRes ⟨z,τ⟩ t := by rw [e]; exact tr
  have ty : Y.char u.aFrob = pEmbeddingRes ⟨z',τ'⟩ t := by rw [e']; exact tr'
  have ti := (isIntegral_algHom_iff E.emb.toIntAlgHom E.emb.injective).mp int
  have tc : house t ≤ B * (u.q : ℝ)^β :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (allNormLe_iff.mp ((allNormLe_map_iff _).mp norm))
  have hi := away.mul_integral ti (by
    rintro a (rfl | rfl)
    · exact nrm.abv_le (by rwa [Chorus.char_single])
    · exact nrm'.abv_le (by rwa [Chorus.char_single]))
  refine ⟨⟨γ*t,hi⟩, ⟨?_,?_⟩, ?_⟩
  · simp [Credit,FRep.char_conj,tx]
  · simp [Credit,FRep.char_conj,ty]
  · rw [mul_assoc]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left tc (house_nonneg γ))

theorem pair (hx : X.TraceOK) (sx : X.Simple) (hy : Y.TraceOK) (sy : Y.Simple)
    (hb : X.IntegralBound ι D β) (ht : X.SameTrace ι Y ι')
    (hv : v.p.val ≠ p) (hv' : v.p.val ≠ p')
    (x : AlgClosure ℚ) :
    ∃ (E : LField) (j : E →+* QpBar p) (j' : E →+* QpBar p') (y : E),
      ι x = j y ∧ ι' x = j' y ∧ Pair β v X Y j j' := by
  obtain ⟨K,xk,dk⟩ := ((LField.eventually_mem_subfield x).and
    (eventually_ge_atTop (⟨D,hb.finite⟩ : LField))).exists
  obtain ⟨i,fixK,u,ne⟩ := exists_change_norm_ne ι ι' K
  obtain ⟨E,⟨nrm,ke⟩,ue⟩ :=
    (((Chorus.full_single sx).normalize_pair (Chorus.full_single sy)
      (fun _ ↦ hx.isContinuous) (fun _ ↦ hy.isContinuous) ι i).and
        (eventually_ge_atTop K) |>.and (LField.eventually_mem_subfield u)).exists
  obtain ⟨⟨z,τ⟩,e⟩ := pEmbeddingRes_surjective (ι.comp E.emb)
  obtain ⟨⟨z',τ'⟩,e'⟩ := pEmbeddingRes_surjective (i.comp E.emb)
  obtain ⟨y,rfl⟩ := LField.mem_subfield.mp (ke xk)
  obtain ⟨t,rfl⟩ := LField.mem_subfield.mp ue
  have hnorm : ‖pEmbeddingRes ⟨z,τ⟩ t‖ ≠ ‖pEmbeddingRes ⟨z',τ'⟩ t‖ := by rw [e,e']; exact ne
  have zz : z ≠ z' := fun h ↦ hnorm (by rw [norm_pEmbeddingRes,norm_pEmbeddingRes,h])
  obtain ⟨γ,R,R',away,ns,ns'⟩ := nrm _ _ τ τ' zz e e'
  exact ⟨E,pEmbeddingRes ⟨z,τ⟩,pEmbeddingRes ⟨z',τ'⟩,y,
    by rw [e]; rfl, by rw [e']; exact (fixK _ xk).symm, ⟨t,hnorm⟩,
    γ, tape_of_rows sx hx.finitelyRamified ns hv, tape_of_rows sy hy.finitelyRamified ns' hv',
    paid hb ht (fun _ hx ↦ fixK _ (dk hx)) (dk.trans ke) e e' away ns ns'⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
