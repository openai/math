module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall
import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Air.VisibleProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-!
# Lifting readings to product wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Valid

open scoped Ac
open FundamentalCurve Pairing Shadow TimeGroup _root_.CategoryTheory

variable {C : Ac.{0}} [Tensor C]
  {S T : Scope C} {k : Type} [Field k] {U : Studio T k} {n : ℕ}
  {B : U.Hall S n} (u : U.Valid) (b : B.Valid)
include u b

omit u b in
lemma _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.pos (B : U.Hall S n) : 0 < n :=
  let i := B.P.inhabited.some
  Nat.zero_le i |>.trans_lt i.isLt

lemma visible {X Y} {g : U.Pose n → T.A X Y} (hg : U.Back g) :
    B.P.Visible g := by
  let := u.laws
  let := u.denoms
  let := b.attained
  exact b.air.generated (c := U.ct n) hg.generated

lemma projects_bg (y : Axes.BG U.K n) :
    ∃ x, B.Projects x y.val := by
  obtain ⟨I,h⟩ := y.prop
  obtain ⟨w,rfl⟩ := U.pool.exists_word I
  obtain ⟨g,hg,e⟩ := u.rep B.pos h
  obtain ⟨_,hf⟩ := b.visible u hg
  exact ⟨_,w,_,_,hf,rfl,e⟩

variable {w : U.pool.Word}

omit b in
lemma projects_single {i} {f : S.A (U.obj w) (U.obj w)} {g} (h : B.Single i f g)
    (hg : U.W.rat g) :
    B.Projects (B.put w f) (fun p => U.s.tr (p i) (U.panel.put w g)) :=
  ⟨w,_,_,h,rfl, funext fun _ => ((u.good.pres w).tr _ hg).symm⟩

lemma projects_axis (i) {y} (hy : U.s.rat y) :
    ∃ x, B.Projects x (fun p => U.s.tr (p i) y) := by
  obtain ⟨w,g,rfl⟩ := u.good.cover y
  have hg := (u.good.pres w).rat_iff.mp hy
  obtain ⟨_,hf⟩ := b.air.unary i hg
  exact ⟨_,projects_single (w := w) u hf hg⟩

lemma projects_scalar (a) :
    B.Projects (algebraMap k B.m.R a) (fun _ => algebraMap k U.m.R a) :=
  ⟨U.pool.emptyWord, _, _, b.scalar _ _, b.good.scalar ..,
    funext fun _ => u.good.scalar ..⟩

/-- Readout synchronized with the panoramic traces. -/
lemma sync : ∃ a : B.Action, a.Sync := by
  classical
  choose f hf using b.projects_bg u
  let r : Axes.BG U.K n →ₐ[k] B.m.R :=
    { toFun := f
      map_one' := (hf _).eq (B.P.proj_one ..)
      map_mul' x y := (hf _).eq ((hf x).mul (hf y))
      map_zero' := by
        apply (hf 0).eq
        change B.Projects 0 (fun _ => 0)
        simpa using b.projects_scalar u 0
      map_add' x y := (hf _).eq ((hf x).add (hf y))
      commutes' c := (hf _).eq (b.projects_scalar u c) }
  choose! g hg using fun i y => b.projects_axis u i (y := y)
  exact ⟨⟨r,g⟩, ⟨hf,hg⟩⟩

variable {a : B.Action} (h : a.Sync)
include h

lemma read_word (y : Axes.BG U.K n) (hy : y.val ∈ (U.stage (U.ct n)).bg w.rows) :
    ∃ (g : U.Pose n → T.A (U.obj w) (U.obj w)) (f : S.A (U.obj w) (U.obj w)),
      U.Back g ∧ B.P.Tracks f g ∧
        (fun p => U.panel.put w (g p)) = y.val ∧ B.put w f = a.read y := by
  obtain ⟨g,hg,e⟩ := u.rep B.pos hy
  obtain ⟨f,hf⟩ := b.visible u hg
  exact ⟨g,f,hg,hf,e, ((h.read y).eq ⟨w,f,g,hf,rfl,e⟩).symm⟩

lemma axis_word (i) {y} (hy : U.s.rat y) (yw : y ∈ U.m.onWord w.rows) :
    ∃ (g : T.A (U.obj w) (U.obj w)) (f : S.A (U.obj w) (U.obj w)),
      U.W.rat g ∧ B.Single i f g ∧ U.panel.put w g = y ∧ B.put w f = a.axis i y := by
  obtain ⟨g,rfl⟩ := u.good.exists_put w yw
  have hg := (u.good.pres w).rat_iff.mp hy
  obtain ⟨f,hf⟩ := b.air.unary i hg
  exact ⟨g,f,hg,hf,rfl, (projects_single (w := w) u hf hg).eq (h.axis i hy)⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Valid
