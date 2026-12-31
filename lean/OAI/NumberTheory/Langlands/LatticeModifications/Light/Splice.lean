module

public import OAI.NumberTheory.Langlands.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneExposure
public import OAI.NumberTheory.Langlands.BUP.Lenient
import OAI.NumberTheory.Langlands.Probe.Show

/-! # Realizing rolls with packed lights -/

@[expose] public section

noncomputable section

-- Quicker unification of rep postcomponents
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Light
open DG Probe Graph.Rep _root_.CategoryTheory _root_.Filter

variable {G : Graph} {σ : Type} {d : σ → ℕ}
  {p : G.Obj → Line ℚ d → Prop}

section
variable {A B C D : DGCat.{0}}

abbrev strip (j : A ⟶ Probe.cat ℚ d B) (x : G.Rep A.Obj)
    (p : G.Obj → Line ℚ d → Prop) : (StripQuiver G p).Rep B.Obj :=
  (Roll.full ((x.post j.h).post (panel ℚ d B).flip)).strip p

theorem strip_post
    {j : A ⟶ Probe.cat ℚ d B} {k : C ⟶ Probe.cat ℚ d D}
    {F : A ⟶ C} {H : B ⟶ D}
    {x : G.Rep A.Obj} {y : G.Rep C.Obj}
    (e : j ≫ H.diag (shape ℚ d) = F ≫ k)
    (i : Nonempty (x.post F.h ≅ y)) :
    Nonempty ((strip j x p).post H.h ≅ strip k y p) := by
  let a : (x.post j.h).post (H.diag (shape ℚ d)).h ≅ y.post k.h :=
    postIso x (j.hComp _).symm ≪≫ postIso x (eqToIso (congrArg _ e)) ≪≫
      postIso x (F.hComp k) ≪≫ isoPost i.some k.h
  let b := (postIso (x.post j.h) (postPanel d H)).symm
  refine ⟨Roll.stripPost _ _ _ ≪≫ ?_⟩
  exact Roll.fullIso (b ≪≫ isoPost a (panel ℚ d D).flip) p

end

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {M : I → Metal}
  {j : ∀ i, Light (C i) (M i) d}
  {J : Light K.cat (Metal.pack U M) d}
  {x : ∀ i, G.Rep (C i).Obj} {X : G.Rep K.cat.Obj}

namespace Spin

variable (a : Spin K j J) (h : K.Issues x X)
include a h

theorem issues :
    (Metal.bup U M).Issues (fun i => strip (j i) (x i) p) (strip J X p) := by
  obtain ⟨g,s,t⟩ := a
  obtain ⟨y,u,v⟩ := h.to_arr
  exact (BUP.Issues.arr _ (strip g y p)).iso
    (fun i => strip_post (s i) (u i)) (strip_post t v)

variable [BUP.Law] [U.CI]
  {R : Roll G (Line ℚ d) (Metal.pack U M).C.Obj}

theorem draws_of_glimmers
    {z : ∀ i, (StripQuiver G R.live).Rep (M i).C.Obj}
    (v : (Metal.bup U M).Issues z (R.strip R.live))
    (g : Glimmers U.f (fun i => strip (j i) (x i) R.live) z) :
    Draws J R X :=
  let m := Metal.matchesNow U M
  ⟨Roll.frame ((a.issues h).glimmers v m.valid m.thin g).some⟩

end Spin

/-- The live portion of the specified roll is realized by component lights.
More precisely, it is vertex-by-vertex and arrow-by-arrow the bounded
ultraproduct in the target metal of the indicated component strip. -/
def Splice (j : ∀ i, Light (C i) (M i) d)
    (x : ∀ i, G.Rep (C i).Obj)
    (R : Roll G (Line ℚ d) (Metal.pack U M).C.Obj) : Prop :=
  (Metal.bup U M).Issues (fun i => strip (j i) (x i) R.live) (R.strip R.live)

variable {R : Roll G (Line ℚ d) (Metal.pack U M).C.Obj}

namespace Splice

section
variable [BUP.Law] [U.CI]

omit [∀ i, Stable (C i)] in
theorem of_glimmers {z : ∀ i, (StripQuiver G R.live).Rep (M i).C.Obj}
    (v : (Metal.bup U M).Issues z (R.strip R.live))
    (g : Glimmers U.f (fun i => strip (j i) (x i) R.live) z) :
    Splice j x R :=
  v.change (Metal.matchesNow U M).lenient g.symm

omit [∀ i, Stable (C i)] in
theorem of_roll {r : ∀ i, Roll G (Line ℚ d) (M i).C.Obj}
    (v : (Metal.bup U M).Issues (fun i => (r i).strip R.live) (R.strip R.live))
    (h : ∀ᶠ i in U.f, Draws (j i) (r i) (x i))
    (k : ∀ v t, R.live v t → ∀ᶠ i in U.f, (r i).live v t) :
    Splice j x R :=
  of_glimmers v (Roll.glimmers h k)

theorem draws (r : Splice j x R) (a : Spin K j J) (h : K.Issues x X) :
    Draws J R X :=
  a.draws_of_glimmers h r .refl

end

variable [PackLaw] [Fintype σ]

omit [∀ i, Stable (C i)] in
theorem bulk [U.CI] (r : Splice j x R) (v) (h : ∀ᶠ t in probeHigh d, R.live v t) :
    (Metal.panel U M d).Bulk (fun i => (j i).obj ((x i).obj v)) :=
  PackLaw.bulk _ _ _ _ (Filter.eventually_map.mp h |>.mono fun t ht =>
    BUP.Issues.repBulk r (Metal.matchesNow U M).lenient ⟨v, bundle d t, ht⟩)

end Splice

namespace Marquee
open Lab

variable {ι : Type} {L : Lab ι} [Fintype σ] [PackLaw]
  {B : Catalog U L} {P : Press B.C} {b : ℕ}
  {j : ∀ i, Light (B.C i) (M i) d} {z : ι → ℂ} {w : σ → ℂ} {r : ℝ}
  {x : ∀ i, G.Rep (B.C i).Obj}

theorem repBulk (h : Marquee B j z w r) (a : B.InPrint b P) (hz : z ∈ L.tube)
    (s : Splice j x R) (k : ∀ v, ∀ᶠ t in probeHigh d, R.live v t)
    (g : ∀ v, B.Band (fun i => (x i).obj v)) :
    (B.K P).RepBulk x := by
  have := a.stock.ci
  exact fun v => h.bulk a hz (g v) (s.bulk v (k v))

end Marquee
end OAI.NumberTheory.Langlands.LatticeModifications.Light
