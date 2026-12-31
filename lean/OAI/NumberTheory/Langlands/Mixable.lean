module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.ToSt
import OAI.Analysis.Langlands.HilbRepGram
import OAI.NumberTheory.Langlands.RatPSD.Core
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Calibration on product frames implies the map to stable vectors -/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open scoped InnerProductSpace

public theorem extend_partial_gram {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ι : Type*} (f : ι → E) (g : ι → V)
    (h : ∀ i j, ⟪f i, f j⟫_ℂ = ⟪g i, g j⟫_ℂ) :
    ∃ T : E →L[ℂ] V,
      (∀ i, T (f i) = g i) ∧
      (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure, ‖T x‖ = ‖x‖) := by
  let U := (Submodule.span ℂ (Set.range f)).topologicalClosure
  have hc : IsClosed (U : Set E) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace U := hc.completeSpace_coe
  let p := U.orthogonalProjectionOnto
  have hf (i) : f i ∈ U :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)
  have hpf (i) : p (f i) = ⟨f i,hf i⟩ :=
    U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f i,hf i⟩

  have hd : Dense (Submodule.span ℂ (Set.range (p ∘ f)) : Set U) := by
    let L := Submodule.span ℂ (Set.range (p ∘ f))
    have hs : Submodule.span ℂ (Set.range f) ≤ L.comap p.toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨i,rfl⟩; exact Submodule.subset_span (s := Set.range (p ∘ f)) ⟨i,rfl⟩)
    intro x
    have eq : p x = x := U.orthogonalProjectionOnto_mem_subspace_eq_self _
    rw [← eq]
    exact (show Set.MapsTo p (Submodule.span ℂ (Set.range f)) (L : Set U) from hs).closure
      p.continuous x.property
  obtain ⟨T,hT⟩ := extend_gram (p ∘ f) g hd (by
    intro i j
    rw [Function.comp_apply, Function.comp_apply, hpf, hpf]
    exact h i j)
  refine ⟨T.toContinuousLinearMap.comp p, hT, ?_, ?_⟩
  · intro x
    exact (T.norm_map _).le.trans (U.norm_orthogonalProjectionOnto_apply_le x)
  · intro x hx
    exact (T.norm_map _).trans (U.norm_orthogonalProjectionOnto_apply hx)

namespace FundamentalCurve.Wires.Engine

open Shadow ED Forms ArithmeticIntersections _root_.CategoryTheory
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}
variable [Division] [Algebra K0 k] [KAction W.scalar] [KTensor W.scalar]
variable (e : W.Engine R) (s : Scalar R)

/-- Can read a product of two framed families, on the tensor wire. -/
@[expose] public def Mixable : Prop :=
  ∀ {d d'} [Fintype d] [Fintype d']
    {D : Diagram d R.B} {D' : Diagram d' R.B} {X Y} {B B' : CommAlgCat k}
    {p p'} {ρ : B →ₐ[k] W.End X} {σ : B' →ₐ[k] W.End Y},
    e.Read s D p ρ → e.Read s D' p' σ →
    ∃ (S : CommAlgCat k) (f : B ⟶ S) (g : B' ⟶ S) (τ : S →ₐ[k] W.End (X ⊗ₒ Y))
      (z : Framed k (d ⊕ d') S),
      (∀ a, τ (f a) = KEnd.left _ X Y (ρ a)) ∧
      (∀ b, τ (g b) = KEnd.right _ X Y (σ b)) ∧
      z.Splits (p.map f.hom) (p'.map g.hom) ∧
      e.Read s (cross s.target D D') z τ

/-- Polarization of arithmetic Gram. -/
@[expose] public def Polarizes : Prop :=
  ∀ {d} [Fintype d] {D : Diagram d R.B}, s.Horizontal D →
    ∀ x y, (gram D (x + y) (x + y)).re =
      (gram D x x).re + (gram D y y).re + 2 * (gram D x y).re

variable [Points k] [Points.FramesAPI k]
variable {s e}

omit [KTensor W.scalar] in
public lemma bil_eq {d} [Fintype d] {D : Diagram d R.B} {X} {B : CommAlgCat k} {p}
    {ρ : B →ₐ[k] W.End X} (hr : e.Read s D p ρ)
    (hc : e.Calibrated s) (hp : Polarizes s) (x y) :
    ((W.meter X).q ρ).bil (p.phi x) (p.phi y) =
      (gram D (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ y)).re := by
  have eq : GaussRat.toComplex ∘ (x + y) = (GaussRat.toComplex ∘ x) + (GaussRat.toComplex ∘ y) :=
    funext fun _ => map_add _ _ _
  have h := hc hr (x + y)
  rw [map_add, RatPSD.add, hc hr x, hc hr y, eq, hp hr.horizontal] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (add_left_cancel h)

variable {P : Pool W.Live} {M : Model k P} {F : W.Frame M} {m : Meter k M.R}

variable (hh : s.IsHeight s.space) (hc : e.Calibrated s) (hp : Polarizes s)
  (hm : e.Mixable s) (hw : F.WireStable m)
include hh hc hp hm hw

lemma inner_re {d d'} [Fintype d] [Fintype d']
    {D : Diagram d R.B} {D' : Diagram d' R.B} {X Y} {B B' : CommAlgCat k}
    {p p'} {ρ : B →ₐ[k] W.End X} {σ : B' →ₐ[k] W.End Y}
    (h : e.Read s D p ρ) (h' : e.Read s D' p' σ) (x y) :
    (⟪s.vec D (GaussRat.toComplex ∘ x), s.vec D' (GaussRat.toComplex ∘ y)⟫_ℂ).re =
      (⟪F.vWire m _ ρ (p.phi x), F.vWire m _ σ (p'.phi y)⟫_ℂ).re := by
  obtain ⟨S,f,g,τ,z,hf,hg,hz,hr⟩ := hm h h'
  rw [hw.inner h.pos h'.pos h.rat h'.rat hr.rat f g hf hg]
  have hx : z.phi (Sum.elim x 0) = Phi.map f (p.phi x) := by
    rw [hz.phi, map_zero, add_zero, Framed.phi_map]
    rfl
  have hy : z.phi (Sum.elim 0 y) = Phi.map g (p'.phi y) := by
    rw [hz.phi, map_zero, zero_add, Framed.phi_map]
    rfl
  have l : GaussRat.toComplex ∘ Sum.elim x 0 = (leftRow (e := d') (GaussRat.toComplex ∘ x)) := by
    ext (_|_) : 1
    · rfl
    · exact map_zero _
  have r : GaussRat.toComplex ∘ Sum.elim 0 y = (rightRow (d := d) (GaussRat.toComplex ∘ y)) := by
    ext (_|_) : 1
    · exact map_zero _
    · rfl
  rw [← hx, ← hy, bil_eq hr hc hp, l, r]
  rw [← Complex.conj_re, inner_conj_symm]
  exact congrArg Complex.re (hh.inner_vec h.horizontal h'.horizontal _ _)

lemma inner_eq {d d'} [Fintype d] [Fintype d']
    {D : Diagram d R.B} {D' : Diagram d' R.B} {X Y} {B B' : CommAlgCat k}
    {p p'} {ρ : B →ₐ[k] W.End X} {σ : B' →ₐ[k] W.End Y}
    (h : e.Read s D p ρ) (h' : e.Read s D' p' σ) (x y) :
    ⟪s.vec D (GaussRat.toComplex ∘ x), s.vec D' (GaussRat.toComplex ∘ y)⟫_ℂ =
      ⟪F.vWire m _ ρ (p.phi x), F.vWire m _ σ (p'.phi y)⟫_ℂ := by
  refine Complex.ext (inner_re hh hc hp hm hw h h' x y) ?_
  have hy : GaussRat.toComplex ∘ (GaussRat.I • y) = Complex.I • (GaussRat.toComplex ∘ y) := by
    funext i
    simp
  have t := inner_re hh hc hp hm hw h h' x (GaussRat.I • y)
  rw [hy, map_smul, Framed.phi_I, hw.turn h'.pos h'.rat, inner_smul_right, inner_smul_right] at t
  simpa using t

/-- Exact calibration on all readings (including all products) gives the map to
stable vectors. Note that we don't assert the unary Gram norm agrees with the
vector norm; the comparison comes directly from mixed inner products. -/
public theorem mixable_hasToSt : e.HasToSt s F m := by
  let Rel (v : s.H) (w : m.St M) :=
    ∃ (d : Type) (_ : Fintype d) (D : Diagram d R.B) (X : W.C) (B : CommAlgCat.{0} k)
      (p : Framed k d B) (ρ : B →ₐ[k] W.End X) (x : d → GaussRat),
      e.Read s D p ρ ∧ v = s.vec D (GaussRat.toComplex ∘ x) ∧ w = F.vWire m X ρ (p.phi x)
  let I := {i : s.H × m.St M // Rel i.1 i.2}
  let f (i : I) := i.val.1
  let g (i : I) := i.val.2
  have hs : Set.range f = {v | e.Visible s v} := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨d,inst,D,X,B,p,ρ,x,h,hf,_⟩ := i.property
      exact ⟨d,inst,D,X,B,p,ρ,x,h,hf⟩
    · rintro ⟨d,inst,D,X,B,p,ρ,x,h,rfl⟩
      exact ⟨⟨(_, _), d,inst,D,X,B,p,ρ,x,h,rfl,rfl⟩, rfl⟩
  obtain ⟨T,ht,hn,he⟩ := extend_partial_gram f g (by
    intro i j
    obtain ⟨_,_,_,_,_,_,_,x,h,hf,hg⟩ := i.property
    obtain ⟨_,_,_,_,_,_,_,y,h',hf',hg'⟩ := j.property
    dsimp only [f, g]
    rw [hf,hg,hf',hg']
    exact inner_eq hh hc hp hm hw h h' x y)
  rw [hs] at he
  apply hasToSt_of_exists
  refine ⟨T,hn,he,?_⟩
  intro d inst X B D p ρ h x
  exact ht ⟨(_, _), d,inst,D,X,B,p,ρ,x,h,rfl,rfl⟩

end FundamentalCurve.Wires.Engine
end OAI.NumberTheory.Langlands
