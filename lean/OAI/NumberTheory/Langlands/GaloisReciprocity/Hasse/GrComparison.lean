module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.ArchProof
public import OAI.AlgebraicGeometry.Langlands.Betti.Report
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HodgeActual
import OAI.AlgebraicGeometry.Langlands.Betti.Traces

/-!
# Trace comparison: Hodge-graded

Transport by base change on algebraic de Rham, then compare
to smooth de Rham via strict comparison over the complexes.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands.EtaleTheory AlgebraicGeometry.Langlands.Betti _root_.CategoryTheory AG Space

lemma bettiDecomp (r : Report) : BettiDecomp where
  decomp X := r.decomposition (HTheory.sp_var X)
  finite X i := r.finite (HTheory.sp_var X) i

variable [BettiDecomp]

attribute [local instance] BettiDecomp.finite

private lemma compare (D : Layers ℂ) (X : Var ℂ) (m : ℕ) (u : D.Op) (f : End X.obj)
    (e : D.V ≃ₗ[ℂ] Bt X.obj m)
    (hf : ∀ a x, e x ∈ Form.F (An X.obj) m a ↔ x ∈ D.fil a)
    (he : ∀ x, e (u.fn x) = Bt.pull f m (e x)) :
    FiniteDimensional ℂ D.V ∧ ∀ a,
      u.tr a = LinearMap.trace ℂ _
        (Bt.pull f m ∘ₗ ((BettiDecomp.decomp X).colors m).p a) := by
  have : FiniteDimensional ℂ D.V := .equiv e.symm
  refine ⟨inferInstance, fun a => ?_⟩
  have h : ∀ b x, x ∈ Form.F (An X.obj) m b → Bt.pull f m x ∈ Form.F (An X.obj) m b :=
    fun _ _ => Form.pullH_F _
  refine Eq.trans ?_ ((BettiDecomp.decomp X m).trace_band _ h _).symm
  have t b : u.trFil b = LinearMap.trace ℂ _
      ((Bt.pull f m).restrict (fun {x} => h b x)) := by
    let E := e.ofSubmodules (D.fil b) (Form.F (An X.obj) m b) (by
      ext y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [hf]
      exact ⟨fun ⟨_,hz,eq⟩ => e.injective eq ▸ hz, fun h => ⟨x,h,rfl⟩⟩)
    rw [Layers.Op.trFil, ← LinearMap.trace_conj' _ E]
    apply congrArg
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := E.surjective y
    change E ((u.part b) (E.symm (E x))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext (he x)
  rw [u.tr_eq,t,t]

/-- Endomorphism compare and finite. -/
def Compared (X : Var ℂ) (m : ℕ) (D : Layers ℂ) (op : End X.obj → D.Op) : Prop :=
  ∀ f, FiniteDimensional ℂ D.V ∧ ∀ a,
    (op f).tr a = LinearMap.trace ℂ _
      (Bt.pull f m ∘ₗ ((BettiDecomp.decomp X).colors m).p a)

theorem compared (r : Report) (X : Var ℂ) (m : ℕ) :
    Compared X m (DR.layers X.obj m) (DR.operation m) := by
  obtain ⟨g,b,st,n⟩ := r.comparison
  have hx := HTheory.sp_var X
  intro f
  refine compare _ X m _ f (LinearEquiv.ofBijective _ (b hx m)) (fun _ => st hx m _) ?_
  have h : (DR.operation m f).fn = DR.pullAlg f m := rfl
  rw [h]
  exact n hx hx f m

attribute [local instance] hodgeTrace

theorem grComparison [Hodge] (hc : ∀ X m, Compared X m (Hodge.dR X m) (Hodge.pullEnd X m)) :
    GrComparison where
  trace {F} _ _ X η m f a := by
    have h := hc _ m (B.endo X η f)
    have := h.1
    refine Eq.trans ?_ (h.2 a)
    exact (Hodge.base X (B.fiber X η) m η _ (pb.isPullback ..)).tr _ _
      (Hodge.pullEnd_map _ _ _ _ _ _ f (B.endo X η f) rfl) a

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
