module

public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Archive
import OAI.NumberTheory.Langlands.GaloisReciprocity.BP.BettiBlocks
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Trace
import OAI.NumberTheory.Langlands.SignTrace
import OAI.AlgebraicGeometry.Langlands.Betti.Traces

/-! Trace comparison for the archive. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open Langlands

open _root_.NumberField AlgebraicGeometry.Langlands.EtaleTheory AlgebraicGeometry.Langlands.Betti _root_.CategoryTheory

variable [BettiDecomp]

class GrComparison [HodgeTrace] : Prop where
  trace {F : Type} [Field F] [NumberField F] (X : Var F) (η : F →+* ℂ) (m : ℕ)
    (f : End X.obj) (a : ℤ) :
    η (grTrace X m a f) =
      LinearMap.trace ℂ _ (B.pull X m η f ∘ₗ (B.colors X η m).p a)

class BarComparison [Cohomology] [FiniteDimensionality] : Prop where
  trace {F : Type} [Field F] [NumberField F] (X : Var F) (m : ℕ)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (v : InfinitePlace F) (h : absDegree v.Comp = 1)
    (f : End X.obj) :
    ι (LinearMap.trace _ _ ((Var.repMap p m f).toLinearMap ∘ₗ (X.rep p m).ρ v.galConj)) =
    LinearMap.trace ℂ _ (B.pull X m (B.η v) f ∘ₗ B.bar X m (B.real v h))

variable {F E : Type} [Field F] [NumberField F] [Field E]

variable (P : Piece F E) (L : System F E) (σ : E →+* ℂ) (m : ℕ)

namespace Piece

omit [NumberField F] in
lemma trace (η : F →+* ℂ) (f : Module.End ℂ (P.Betti σ m η))
    (t : Module.End ℂ (B.H P.Y η m)) (hf : ∀ x : P.Betti σ m η, t.rTensor _ x.val = (f x).val) :
    LinearMap.trace ℂ _ f = (Fintype.card P.G : ℂ)⁻¹ * ∑ g,
      LinearMap.trace ℂ _ (B.pull P.Y m η (P.right g) ∘ₗ t) * σ (P.U.char g) := by
  let p := (Fintype.card P.G : ℂ)⁻¹ • ∑ g, P.action σ m η g
  have mem x : p x ∈ P.Betti σ m η := by
    intro g
    simp only [p,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,
      ← Module.End.mul_apply, ← map_mul]
    congr 1; exact Equiv.sum_comp (Equiv.mulLeft g) (fun a => P.action σ m η a x)
  have fix x (hx : x ∈ P.Betti σ m η) : p x = x := by
    simp [p,LinearMap.sum_apply,hx _, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [← trace_project p _ mem fix _ _ hf, LinearMap.trace_comp_comm']
  unfold p
  rw [LinearMap.smul_comp,show (∑ g, P.action σ m η g) ∘ₗ t.rTensor _ =
    ∑ g, P.action σ m η g ∘ₗ t.rTensor _ from LinearMap.ext (by simp [LinearMap.sum_apply]),map_smul,map_sum,smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← FRep.char_map]
  dsimp only [action, MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.rTensor]
  rw [← TensorProduct.map_comp, LinearMap.trace_tensorProduct']
  rfl

end Piece

namespace System
-- Adapted from FRep.Basic

omit [BettiDecomp] in
private theorem trace_pi {ι : Type} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (f : ∀ i, V i →ₗ[ℂ] V i) :
    LinearMap.trace ℂ _ (LinearMap.pi (fun i => f i ∘ₗ LinearMap.proj i)) =
      ∑ i, LinearMap.trace ℂ _ (f i) := by
  classical
  have : LinearMap.pi (fun i => f i ∘ₗ LinearMap.proj i) =
      ∑ i, LinearMap.single ℂ V i ∘ₗ f i ∘ₗ LinearMap.proj i := by
    apply LinearMap.ext; intro x; funext i
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  congr 1; apply LinearMap.ext; intro x; simp


theorem dimension [HodgeTrace] [GrComparison] (η) (a) :
    L.hodge σ η m a = Module.finrank ℂ ((L.colors σ m η).sector a) := by
  rw [← Colors.trace_p, hodge]
  refine Eq.trans ?_ (trace_pi (fun i => ((L.obj i).colors σ m η).p a)).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Piece.hodge, Piece.trace _ _ _ _ _ ((B.colors _ η m).p a) (fun _ => rfl)]
  simp_rw [GrComparison.trace]

variable [Cohomology] [FiniteDimensionality] [BarComparison]
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

lemma trace_bar (v : InfinitePlace F) (h : absDegree v.Comp = 1) :
    ι ((L.rep σ m ι).char v.galConj) =
      LinearMap.trace ℂ _ (L.bar σ m (B.real v h)) := by
  rw [rep, char_V, map_sum, bar, trace_pi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Piece.char_V,map_mul,map_inv₀,map_natCast,map_sum,
    Piece.trace _ _ _ _ _ (B.bar _ m (B.real v h)) (fun _ => rfl)]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, BarComparison.trace _ _ ι v h]
  simp

theorem archive [HodgeTrace] [GrComparison] [PeriodRings] [LocalWDData] [GeoAPI]
    (h : L.FullClaim σ m ι) : L.Archive σ m ι where
  toFullClaim := h
  dimension := L.dimension σ m
  parameter v P := by
    refine BP.iff_archBlocks _ _ ⟨fun w => L.swap σ m (B.real v w),
      fun w => L.bar_sq σ m (B.real v w)⟩ _ _ _
      (h.realization.presents v) ?_ ?_ P
    · intro a
      exact_mod_cast (h.realization.ht_hodge (B.η v) a).trans (L.dimension ..)
    · intro w
      rw [← L.trace_bar σ m ι v w,FRep.archHT,h.realization.geometric.ht_card]
      have g := congrArg ι ((L.rep σ m ι).twice_plusDim v)
      rw [map_add] at g
      simpa [map_ofNat] using (eq_sub_of_add_eq' g.symm)

end System
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
