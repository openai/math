module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Level
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift

/-!
# Products of varieties in the slice model

Wide pullback of finitely many smooth quasi-projective varieties over
qbar: points as tuples, preserving arithmeticity, holomorphy and the
local coordinate predicate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

open AlgebraicGeometry CategoryTheory Analytic SFT
open Filter Topology

variable {X Y : Var} {ι κ : Type}

lemma coord_reindex {s : pts X} {y : pts X → ι → ℂ} (h : LocalCoord s y) (e : κ ≃ ι) :
    LocalCoord s (fun t => y t ∘ e) := by
  obtain ⟨h0, z, hz, hc, h⟩ := h
  refine ⟨by simp [h0], z ∘ e, fun i => hz _, hc.reindex e, ?_⟩
  exact h.mono fun _ ht => congrArg (· ∘ e) ht

lemma coord_prod {s : pts (X.prod Y)} {x : pts X → ι → ℂ} {y : pts Y → κ → ℂ}
    (hx : LocalCoord ((fst _ _).pt s) x) (hy : LocalCoord ((snd _ _).pt s) y) :
    LocalCoord s (fun t => Sum.elim (x ((fst _ _).pt t)) (y ((snd _ _).pt t))) := by
  let f := fst X Y
  let g := snd X Y
  obtain ⟨hx0, z, hz, hc, hx⟩ := hx
  obtain ⟨hy0, w, hw, hd, hy⟩ := hy
  rw [pt_val, Scheme.pt.support_pt] at hz hw hc hd
  refine ⟨?_, Sum.elim (f.hom.rawMap ∘ z) (g.hom.rawMap ∘ w), ?_, ?_, ?_⟩
  · simp only [hx0, hy0]
    funext i; cases i <;> rfl
  · rintro (i|j)
    · exact (hz i).map _ _
    · exact (hw j).map _ _
  · nth_rw 1 [← f.over]
    convert (hd.baseChange (prod_pb _ _).flip |>.comp hc) using 1
    funext i; cases i <;> rfl
  · filter_upwards [(f.continuous_pt _).continuousAt.eventually hx,
      (g.continuous_pt _).continuousAt.eventually hy] with t h1 h2
    rw [h1, h2, pt_val, pt_val]
    funext i; cases i <;> exact Scheme.pt.eval_pt ..


variable {I : Type} {V : I → Var}

/-- Finite product with useful analytic properties. -/
structure Wide (X : Var) (p : ∀ i, X ⟶ V i) : Prop where
  smooth : Smooth X.π
  qp : IsQuasiProjective X.π
  ext {T : Scheme} {a b : T ⟶ X.X} : a ≫ X.π = b ≫ X.π →
    (∀ i, a ≫ (p i).hom = b ≫ (p i).hom) → a = b
  lift {T : Scheme} (s : T ⟶ Sp qbar) (a : ∀ i, T ⟶ (V i).X) :
    (∀ i, a i ≫ (V i).π = s) → ∃ g, g ≫ X.π = s ∧ ∀ i, g ≫ (p i).hom = a i
  hol {T : Type} [TopologicalSpace T] [Plots T] (f : T → pts X) (t : T) :
    (∀ i, HolAt ((p i).pt ∘ f) t) → HolAt f t
  coord {σ : I → Type} (s : pts X) (y : ∀ i, pts (V i) → σ i → ℂ) :
    (∀ i, LocalCoord ((p i).pt s) (y i)) →
    LocalCoord s (fun t (j : Σ i, σ i) => y j.1 ((p j.1).pt t) j.2)

namespace Wide

lemma of_equiv {I' : Type} (e : I' ≃ I) (p : ∀ i, X ⟶ V i)
    (h : Wide X (fun i => p (e i))) : Wide X p where
  smooth := h.smooth
  qp := h.qp
  ext h1 h2 := h.ext h1 fun _ => h2 _
  lift s a ha := by
    obtain ⟨g, hg, hga⟩ := h.lift s (fun i => a (e i)) (fun _ => ha _)
    exact ⟨g, hg, e.forall_congr_right.mp hga⟩
  hol _ _ hf := h.hol _ _ fun _ => hf _
  coord {σ} s y hy := by
    let E := e.sigmaCongrLeft (β := σ)
    convert coord_reindex (h.coord s (fun i => y (e i)) (fun _ => hy _)) E.symm using 1
    funext t j
    obtain ⟨j, rfl⟩ := E.surjective j
    rw [Function.comp_apply, E.symm_apply_apply]; rfl

lemma empty [IsEmpty I] :
    Wide (V := V) (base _) (fun i => isEmptyElim i) where
  smooth := inferInstanceAs (Smooth (𝟙 _))
  qp := inferInstanceAs (IsQuasiProjective (𝟙 _))
  ext h1 _ := by simpa using h1
  lift s _ _ := ⟨s, Category.comp_id _, fun i => isEmptyElim i⟩
  hol f t _ := by
    have : f = fun _ => f t := funext fun _ => Subsingleton.elim ..
    rw [this]
    exact regAt_const
  coord s y _ :=
    ⟨Subsingleton.elim .., fun i => isEmptyElim i, fun i => isEmptyElim i,
      Scheme.Hom.chart_empty.mpr (Scheme.Hom.etaleAt (𝟙 (Sp qbar)) _),
      .of_forall (fun _ => Subsingleton.elim ..)⟩


def sigmaOption (σ : Option I → Type) :
    (Σ i, σ i) ≃ (σ none ⊕ Σ i, σ (some i)) where
  toFun
    | ⟨none, j⟩ => .inl j
    | ⟨some i, j⟩ => .inr ⟨i, j⟩
  invFun := Sum.elim (fun j => ⟨none, j⟩) (fun j => ⟨some j.1, j.2⟩)
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

lemma option (V : Option I → Var) (hs : Smooth (V none).π)
    (hq : IsQuasiProjective (V none).π)
    {p : ∀ i, X ⟶ V (some i)} (h : Wide X p) :
    Wide (V := V) ((V none).prod X)
      (Option.rec (fst _ _) (fun i => snd _ _ ≫ p i)) where
  smooth := by
    rw [← (fst _ _).over]
    have : Smooth (fst (V none) X).hom :=
      MorphismProperty.of_isPullback (prod_pb _ _).flip h.smooth
    infer_instance
  qp := by
    rw [← (fst _ _).over]
    have : IsQuasiProjective (fst (V none) X).hom :=
      MorphismProperty.of_isPullback (prod_pb _ _).flip h.qp
    infer_instance
  ext h1 h2 := by
    apply (prod_pb _ _).hom_ext (h2 none)
    apply h.ext
    · simpa using h1
    · intro i
      rw [Category.assoc, Category.assoc]
      exact h2 (some i)
  lift s a ha := by
    obtain ⟨g, hg, hga⟩ := h.lift s (fun i => a (some i)) (fun _ => ha _)
    have pb := prod_pb (V none) X
    refine ⟨pb.lift (a none) g ((ha none).trans hg.symm), ?_, ?_⟩
    · rw [← (snd _ _).over, pb.lift_snd_assoc, hg]
    · rintro (_|i)
      · exact pb.lift_fst ..
      · change _ ≫ (snd _ _).hom ≫ (p i).hom = _
        rw [pb.lift_snd_assoc, hga]
  hol f t hf := by
    refine regAt_prod_iff.mpr ⟨hf none, h.hol _ _ fun i => ?_⟩
    convert hf (some i) using 1
    exact funext fun _ => (pt_comp ..).symm
  coord {σ} s y hy := by
    have hi (i) : LocalCoord ((p i).pt ((snd _ _).pt s)) (y (some i)) := by
      rw [← pt_comp]
      exact hy _
    convert coord_reindex (coord_prod (show LocalCoord ((fst _ _).pt s) _ from hy none)
      (h.coord _ (fun i => y (some i)) hi)) (sigmaOption σ) using 1
    funext t j
    rcases j with ⟨_|i, j⟩
    · rfl
    · change y (some i) ((snd _ _ ≫ p i).pt t) j = _
      rw [pt_comp]; rfl


lemma exists_wide [Finite I] (V : I → Var) (hs : ∀ i, Smooth (V i).π)
    (hq : ∀ i, IsQuasiProjective (V i).π) :
    ∃ (X : Var) (p : ∀ i, X ⟶ V i), Wide X p := by
  induction I using Finite.induction_empty_option with
  | h_empty => exact ⟨_, _, empty⟩
  | h_option ih =>
    obtain ⟨X, p, h⟩ := ih (V ∘ some) (fun _ => hs _) (fun _ => hq _)
    exact ⟨_, _, option V (hs _) (hq _) h⟩
  | of_equiv e ih =>
    obtain ⟨X, p, h⟩ := ih (V ∘ e) (fun _ => hs _) (fun _ => hq _)
    obtain ⟨p, rfl⟩ := (e.piCongrLeft (fun i => X ⟶ V i)).symm.surjective p
    exact ⟨X, p, of_equiv e p h⟩

variable {p : ∀ i, X ⟶ V i} (h : Wide X p)
include h

open Limits in
def isLimit : IsLimit (WidePullbackCone.mk (f := fun i => (V i).π)
    X.π (fun i => (p i).hom) (fun i => (p i).over)) := by
  choose g hg hp using fun (c : WidePullbackCone (fun i => (V i).π)) =>
    h.lift c.base c.π c.condition
  exact WidePullbackCone.IsLimit.mk _ g hg hp fun c m h1 h2 =>
    h.ext (h1.trans (hg c).symm) fun i => (h2 i).trans (hp c i).symm

lemma pt_bijective {R : Type} [CommRing R] (s : (Sp qbar).pt R) :
    Function.Bijective (fun x : X.pt s => fun i => (p i).pt x) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply Scheme.pt.ext
    apply h.ext
    · exact congrArg Scheme.pt.hom (x.property.trans y.property.symm)
    · intro i
      exact congrArg Scheme.pt.hom (congrArg Subtype.val (congrFun e i))
  · intro x
    obtain ⟨g, hg, hx⟩ := h.lift s.hom (fun i => (x i).val.hom)
      (fun i => congrArg Scheme.pt.hom (x i).property)
    exact ⟨⟨⟨g⟩, Scheme.pt.ext hg⟩, funext fun i => Subtype.ext (Scheme.pt.ext (hx i))⟩

lemma arith [Models] (x : pts X) (hx : ∀ i, Arith ((p i).pt x)) : Arith x := by
  simp only [Models.arith_iff] at *
  choose y hy using hx
  obtain ⟨y, rfl⟩ := (h.pt_bijective _).surjective y
  refine ⟨y, ?_⟩
  have hc : (Sp.pt (RingHom.id (↥qbar))).map (algebraMap _ ℂ) = kemb := by
    simp [kemb]
  suffices (y.map _).cast hc = x from congrArg Subtype.val this
  apply (h.pt_bijective _).injective
  funext i
  simp only [Hom.pt_cast, Hom.pt_map]
  exact Subtype.ext (hy i)

def pt : pts X ≃ (∀ i, pts (V i)) := Equiv.ofBijective _ (h.pt_bijective _)

lemma pt_apply (x) (i) : h.pt x i = (p i).pt x := rfl

lemma proj_symm (x) (i) : (p i).pt (h.pt.symm x) = x i :=
  congrFun (h.pt.apply_symm_apply x) i

lemma iso_symm [Finite I] (x) : HolIsoAt h.pt.symm x := by
  refine ⟨h.hol _ _ fun i => ?_, h.pt,
    regAt_pi.mpr (fun i => (p i).regAt_pt _),
    .of_forall h.pt.apply_symm_apply, .of_forall h.pt.symm_apply_apply⟩
  simpa only [Function.comp_def, proj_symm] using
    (show HolAt (fun y => y i) x from regAt_apply i)

end Wide

lemma iso_pi [Finite I] {U : I → Type*} {W : I → Type*}
    [∀ i, TopologicalSpace (U i)] [∀ i, TopologicalSpace (W i)]
    [∀ i, Plots (U i)] [∀ i, Plots (W i)]
    (f : ∀ i, U i → W i) (u : ∀ i, U i) (h : ∀ i, HolIsoAt (f i) (u i)) :
    HolIsoAt (fun x i => f i (x i)) u := by
  choose g hg h1 h2 using fun i => (h i).exists_inverse
  refine ⟨regAt_pi.mpr (fun i => (h i).holAt.comp (regAt_apply i)),
    fun y i => g i (y i),
    regAt_pi.mpr (fun i => (hg i).comp (f := fun x : ∀ i, W i => x i) (regAt_apply i)), ?_, ?_⟩
  · simp only [EventuallyEq, funext_iff, eventually_all]
    exact fun i => (continuous_apply i).continuousAt.eventually (h1 i)
  · simp only [EventuallyEq, funext_iff, eventually_all]
    exact fun i => ((continuous_apply i).continuousAt (x := fun i => f i (u i))).eventually
      (h2 i)

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint
