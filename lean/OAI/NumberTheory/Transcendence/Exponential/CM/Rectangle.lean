module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Identity
public import OAI.NumberTheory.Transcendence.Exponential.CM.Realize

/-!
# Period classes and rectangle identities

Applying the rectangle method and theta derivatives. Constructs
`CMValues` for the actual CM periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open AlgebraicGeometry NumberField AGp CMData Siegel MClass

/-- Compatibility of abstract values with actual periods. -/
def CMValues.Genuine (v : CMValues) : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [IsCMField E]
    {D : CMData E} {p x z}, D.HasType p → D.Eigenperiod x z → v.value p x = mclass z

def CMRelations : Prop := ∃ v : CMValues, v.Genuine

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace CMValues

variable [CMFacts] {v : CMValues} (hv : v.Genuine)
include hv

lemma Genuine.value_mem (p : CMType E) (x) : v.value p x ∈ cmSpace := by
  obtain ⟨D, hp⟩ := CMFacts.exists_data p
  obtain ⟨z, hz⟩ := CMFacts.exists_eigenperiod D x
  rw [hv hp hz]
  exact hz.mem_cmSpace

lemma Genuine.space_eq : v.space = cmSpace := by
  refine le_antisymm (v.space_le _ (fun _ => hv.value_mem _)) (cmSpace_le v.tate_mem_space ?_)
  rintro z ⟨_, _, _, _, D, x, hz⟩
  rw [← hv D.hasType_cmType hz]
  exact v.value_mem_space _ _

lemma Genuine.exists_label (h : ∀ G l, (l, 0) ∈ v.graphAt G → l = 0) :
    ∃ L, IsLabel L ∧ Set.InjOn L cmSpace := by
  rw [← hv.space_eq]
  obtain ⟨L, hg, hi⟩ := v.exists_label h
  refine ⟨L, ⟨hg v.tate_mem_graph, ?_⟩, hi⟩
  intro _ _ _ _ D x z hz
  rw [← hv D.hasType_cmType hz, D.label_eq]
  exact hg (v.value_mem_graph _ _)

end CMValues

variable [ExpTheory] [HomTheory] [UVETheory] [PairTheory]
variable [Theta.Algebraize] [Theta.Derivative]

open Matrix in
lemma CMData.HasType.thetaDerivative {D : CMData E} {p : CMType E} (hp : D.HasType p)
    (x : E →+* ℂ) {g : ℕ} {τ : Mat g} (ht : IsSiegel τ) (ha : IsArithmetic τ)
    {v} (hv : p.Pure (C τ) v) {a b} (h₁ : θ₀ a τ ≠ 0) (h₂ : θ₀ b τ ≠ 0) :
    Has (fderiv ℂ (fun z => θχ a τ z / θχ b τ z) 0 (W τ *ᵥ (x ∘ v))) (D.value x) := by
  obtain ⟨A, m, hA, _, he⟩ := Theta.Algebraize.exists_mark ht ha
  let d := fderiv ℂ (fun z => θχ a τ z / θχ b τ z) 0
  let ω := d.toLinearMap.comp (m.lie ht he).symm.toLinearMap
  have hω : LieAlgebraic ω := Theta.Derivative.arithmetic ht ha hA m he h₁ h₂
  rw [← (m.lie ht he).symm_apply_apply (W τ *ᵥ _), Mark.lie_W]
  exact hp.ray_period hA (m := m) (he.symm ▸ hv) x ω hω

variable [RectPeriod]

lemma rect_values (D : CMType E → CMData E) (hd : ∀ p, (D p).HasType p)
    (x : E →+* ℂ) {p q r s : CMType E}
    (hp : x ∈ p) (hq : x ∈ q) (hr : x ∈ r) (hs : x ∈ s)
    (he : p.delta + q.delta = r.delta + s.delta) :
    (D p).value x + (D q).value x = (D r).value x + (D s).value x := by
  choose c ne hc using fun t => exists_mclass ((D t).value x)
  simp_rw [← hc, ← mclass_mul (ne _) (ne _)]
  refine (mclass_eq_iff (mul_ne_zero (ne _) (ne _)) (mul_ne_zero (ne _) (ne _))).mpr ?_
  refine RectPeriod.period x c (fun t _ => ne t) ?_ p q r s hp hq hr hs he
  intro t _ _ _ ht _ ha _ hv _ _ _ h₁ h₂
  rw [← has_iff (ne _), hc]
  exact (hd t).thetaDerivative x ht ha hv h₁ h₂

theorem CMRelations.assemblyStep [CMFacts] : CMRelations := by
  choose D hd using @CMFacts.exists_data _
  let v : CMValues := {
    value := fun p => (D p).value
    pull := fun f p x => ((hd p).value_pull f (hd _) x).symm
    polarization := by
      intro E _ _ _ p x
      rw [← (D p).value_polarization x, star_emb, (hd p).value_pull _ (hd _) x,
        CMType.pull_conj]
    rectangle := fun _ _ _ _ x => rect_values D hd x }
  exact ⟨v, fun hp hz => ((hd _).value_eq hp _).trans hz.mclass.symm⟩

end OAI.NumberTheory.Transcendence.Exponential
