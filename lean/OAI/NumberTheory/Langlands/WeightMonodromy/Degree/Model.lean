module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Separate
public import OAI.NumberTheory.Langlands.Generated
import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Jordan
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Model for the label category
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module LAG GM

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}
variable {n : Type} [Fintype n] [DecidableEq n]

variable {G : Subgroup (Gl n (QpBar p))} {r : AbsGal F →* G}

structure Model (X : FRep (QpBar p) (AbsGal F)) (r : AbsGal F →* G) : Prop where
  iso : X.Iso ((taut G).comp r)
  dense : ZDense (QpBar p) (Set.range r)

theorem Model.labels (m : Model X r) (v : X.TensorGenerated V) :
    ∃ Y : FRep (QpBar p) G, Y.Algebraic ∧ V.Iso (Y.comp r) :=
  (tensorGenerated_comp_iff m.dense).mp (m.iso.symm.tensorGenerated.trans v)

theorem model_descend {K : Type} [Field K]
    (iso : X.Iso ((taut G).comp r)) (f : ClosureHom F K)
    (hd : ZDense (QpBar p) (Set.range (r.comp f.galMap.toMonoidHom))) :
    Descend X f := by
  have m : Model (X.galRes f) (r.comp f.galMap.toMonoidHom) :=
    ⟨iso.comp _, hd⟩
  intro V v
  obtain ⟨Y,a,e⟩ := m.labels v
  exact ⟨Y.comp r, iso.tensorGenerated.trans ((tensorGenerated_iff.mpr a).comp r), e⟩

theorem Model.point (m : Model X r)
    (hc : ZClosed (QpBar p) (G : Set (Gl n (QpBar p)))) (g : AbsGal F) :
    ∃ s, PointOf X g (taut G) s ∧ values (taut G) s = values (taut G) (r g) := by
  obtain ⟨s,sp,j⟩ := jordan hc (r g)
  have e := j _ (taut_algebraic G)
  refine ⟨s,⟨sp,by rw [m.iso.roots]; exact e, m.iso.dim.symm, ?_⟩, by unfold values; rw [e]⟩
  intro V v
  obtain ⟨Y,a,i⟩ := m.labels v
  refine ⟨Y,tensorGenerated_iff.mpr a, fun n => ?_⟩
  rw [← FRep.powerSum_roots, ← V.powerSum_roots, j _ a, i.roots]
  rfl

theorem Model.rigid (m : Model X r) {S}
    (d : ∀ U, U ⊆ S → IsOpen U → U.Nonempty → ∀ g ∈ S,
      r g ∈ zClosure (QpBar p) (r '' U)) : Rigid X S := by
  rintro U sub o ne V W v w l h g hg
  obtain ⟨Y,a,e⟩ := m.labels v
  obtain ⟨Z,b,f⟩ := m.labels w
  rw [e.char,f.char] at h ⊢
  have c : ZClosed (QpBar p) {x | Y.char (x^l) = Z.char (x^l)} :=
    zClosed_eq (a.regular_char.comp (regular_id.pow _)) (b.regular_char.comp (regular_id.pow _))
  change Y.char (r (g^l)) = Z.char (r (g^l))
  rw [map_pow]
  exact zClosure_minimal (by
    rintro _ ⟨t,ht,rfl⟩
    simp only [Set.mem_ofPred_eq, ← map_pow]
    exact h t ht) c (d U sub o ne g hg)
