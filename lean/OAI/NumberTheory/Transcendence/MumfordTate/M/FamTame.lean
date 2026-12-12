module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Lefschetz.Move
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

/-- Standard base point for complex points of schemes over ℚ. -/
abbrev ratCx : (Sp ℚ).pt ℂ := Sp.pt (algebraMap ℚ ℂ)

/-- The algebro-geometric input to the family construction.

`U` is the smooth affine of dimension `d=r+1` whose middle cohomology
we want to measure. It is open in `X`, with strict normal crossings
boundary (`isB`). We have a possibly larger boundary `D` with smaller
open complement `W`. A later step using `W` requires cohomological
vanishing; that is not part of `Farm`. -/
structure Farm where
  X : SchFT ℚ
  U : X.X.Opens
  W : X.X.Opens
  r : ℕ
  n : ℕ
  D : Fin n → X.X.IdealSheafData
  isB : Finset (Fin n)
  projective : IsProjective X.π
  snc : X.π.SNC D
  dim (x : X.X) : X.π.rdim x = r+1
  lower : 2 ≤ r
  memU (x : X.X) : x ∈ U ↔ ∀ i ∈ isB, x ∉ (D i).support
  memW (x : X.X) : x ∈ W ↔ ∀ i, x ∉ (D i).support
  hyperplane :
    ∃ (ι : Type) (_ : Finite ι) (e : X.X ⟶ PSpace ι) (i : ι),
      IsClosedImmersion (Limits.prod.lift X.π e) ∧
      ∀ x, e x ∈ PSpace.chart i ↔ x ∈ U
  affine : IsAffine (X.openSub U).X
  connected : PathConnectedSpace ((X.openSub U).pt ratCx)

namespace Farm

attribute [instance] projective affine connected

variable (F : Farm)

abbrev d := F.r+1

abbrev A := F.X.openSub F.U

lemma W_le_U : F.W ≤ F.U :=
  fun x hx => (F.memU x).mpr (fun i _ => (F.memW x).mp hx i)

instance : Smooth F.X.π := F.snc.smooth

end Farm

/-! ### Analytic pencil conditions -/

namespace Pencil

/-- The local picture of a complex Morse singularity. -/
def MorseAt (d : ℕ) {T : Type} [TopologicalSpace T] (g : T → ℂ) (x : T) : Prop :=
  ∃ e : OpenPartialHomeomorph T (EuclideanSpace ℂ (Fin d)),
    x ∈ e.source ∧ e x = 0 ∧
    ∀ y ∈ e.source, g y = g x + ∑ i, (e y i)^2

variable {T E : Type} [TopologicalSpace T] [TopologicalSpace E]

/-- The parameters will range through `E × ℂ` with `E` a vector space;
for the pencil we take the line over `s : E`. -/
def line (s : E) : C(ℂ, E × ℂ) := ⟨fun z ↦ (s, z), by fun_prop⟩

/-- Pullback to the pencil. -/
abbrev PB (f : T → E × ℂ) (s : E) :=
  {p : T × ℂ // f p.1 = line s p.2}

abbrev proj (f : T → E × ℂ) (s : E) (p : PB f s) : ℂ := p.val.2

/-- Pencil with only isolated Morse singularities in distinct fibers.
We use paths between critical values; around those paths,
small transverse circles lie in `good`. -/
structure IsPencil (d : ℕ) (f : T → E × ℂ) (good : Set (E × ℂ))
    (s : E) (nodes : Set (PB f s)) : Prop where
  cofinite : ((line s ⁻¹' good)ᶜ).Finite
  move (x : PB f s) : x ∉ nodes → Betti.CanMove (proj f s) ∅ x
  morse (x : PB f s) : x ∈ nodes → MorseAt d (proj f s) x
  bad (x : PB f s) : x ∈ nodes → line s (proj f s x) ∉ good
  inj : nodes.InjOn (proj f s)
  links (x y : PB f s) : x ∈ nodes → y ∈ nodes →
    ∃ p : Path (line s (proj f s x)) (line s (proj f s y)),
      ∃ r : ℝ, 0 < r ∧
        ∀ t (w : ℂ), w ≠ 0 → ‖w‖ < r → ((p t).1, (p t).2 + w) ∈ good

end Pencil

namespace TameFamily

variable {S X : SchFT ℚ}

/-- Complex open corresponding to an open subscheme. -/
abbrev copen (U : S.X.Opens) : Set (S.pt ratCx) :=
  Set.range (S.openImm U).pt

/-- Over an open `U` of X, triviality of the family via the given
projection and the projection away from the pencil coordinate. -/
def TrivialOver {E : Type} [TopologicalSpace E] (p : S ⟶ X)
    (f : S.pt ratCx → E × ℂ) (U : X.X.Opens) : Prop :=
  IsHomeomorph
    (fun x : (S.openSub (p.hom ⁻¹ᵁ U)).pt ratCx =>
      ((p.openSub (p.hom ⁻¹ᵁ U) U le_rfl).pt x, (f ((S.openImm _).pt x)).1))

end TameFamily

open TameFamily Pencil Betti

/-- The tame family for a Farm, with Picard-Lefschetz geometry. -/
structure TameFamily (F : Farm) where
  S : SchFT ℚ
  p : S ⟶ F.X
  σ : Type
  [finite : Fintype σ]
  f : C(S.pt ratCx, (σ → ℂ) × ℂ)
  good : Set ((σ → ℂ) × ℂ)
  s : σ → ℂ
  nodes : Set (PB f s)
  proper : IsProperMap f
  open_good : IsOpen good
  path_good : IsPathConnected good
  smooth : Smooth S.π
  path_S : PathConnectedSpace (S.pt ratCx)
  trivial (U : F.X.X.Opens) : U ≤ F.U → TrivialOver p f U
  move_boundary (x : S.pt ratCx) :
    x ∉ copen (p.hom ⁻¹ᵁ F.U) → CanMove f (copen (p.hom ⁻¹ᵁ F.U)) x
  move_good (x : S.pt ratCx) :
    f x ∈ good → CanMove f (copen (p.hom ⁻¹ᵁ F.W)) x
  pencil : IsPencil F.d f good s nodes
  algebraic :
    ∃ (P V : SchFT ℚ) (g : S.X ⟶ P.X) (v : P.X ⟶ V.X)
      (e : P.X.pt ℂ ≃ (σ → ℂ) × ℂ) (c : V.X.pt ℂ ≃ (σ → ℂ)),
      IsAffine P.X ∧ IsAffine V.X ∧ IsClosedImmersion (Limits.prod.lift p.hom g) ∧
      Smooth (g ≫ v) ∧
      (∀ x : S.pt ratCx, f x = e (g.pt x.val)) ∧ (∀ y, (e y).1 = c (v.pt y)) ∧
      (∀ x, f x ∈ good → g.SmoothAt (x.val.hom (IsLocalRing.closedPoint ℂ)))

attribute [instance] TameFamily.finite TameFamily.path_S

/-! ### Pullback of a trivialization to the pencil -/

namespace Pencil

variable {T E B : Type} [TopologicalSpace T] [TopologicalSpace E] [TopologicalSpace B]
  {p : T → B} {f : T → E × ℂ}

lemma homeo_PB (cf : Continuous f)
    (h : IsHomeomorph (fun x => (p x, (f x).1))) (s : E) :
    IsHomeomorph (fun x : PB f s => p x.val.1) := by
  let e := h.homeomorph _
  let g (y : B) := e.symm (y, s)
  have cg : Continuous g := e.symm.continuous.comp (continuous_id'.prodMk continuous_const)
  have hg (y : B) : (p (g y), (f (g y)).1) = (y,s) := e.apply_symm_apply _
  let a : PB f s ≃ₜ B := {
    toFun := fun x => p x.val.1
    invFun := fun y => ⟨(g y, (f (g y)).2), Prod.ext (congrArg Prod.snd (hg y)) rfl⟩
    continuous_toFun := h.continuous.fst.comp continuous_subtype_val.fst
    continuous_invFun := (cg.prodMk (cf.snd.comp cg)).subtype_mk _
    left_inv := by
      rintro ⟨⟨x, z⟩, hx : f x = (s,z)⟩
      have : g (p x) = x := by
        change e.symm (p x,s) = x
        have : e x = (p x,s) := Prod.ext rfl (congrArg Prod.fst hx)
        rw [← this, e.symm_apply_apply]
      exact Subtype.ext (Prod.ext this (show (f (g (p x))).2 = z by rw [this,hx]))
    right_inv := fun y => congrArg Prod.fst (hg y) }
  exact a.isHomeomorph

end Pencil

namespace TameFamily

variable {F : Farm} (G : TameFamily F)

abbrev E := G.σ → ℂ
abbrev P := G.E × ℂ

abbrev overOpen (U : F.X.X.Opens) := G.S.openSub (G.p.hom ⁻¹ᵁ U)
abbrev inc (U : F.X.X.Opens) : G.overOpen U ⟶ G.S := G.S.openImm _
abbrev pOpen (U : F.X.X.Opens) : G.overOpen U ⟶ F.X.openSub U :=
  G.p.openSub _ U le_rfl

def fOpen (U : F.X.X.Opens) : C((G.overOpen U).pt ratCx, G.P) :=
  ⟨fun x => G.f ((G.inc U).pt x),
    G.f.continuous.comp (((G.inc U).hom.continuous_pt.comp continuous_subtype_val).subtype_mk _)⟩

lemma trivial' {U : F.X.X.Opens} (hU : U ≤ F.U) :
    IsHomeomorph (fun x => ((G.pOpen U).pt x, (G.fOpen U x).1)) :=
  G.trivial U hU

lemma trivial_pencil {U : F.X.X.Opens} (hU : U ≤ F.U) :
    IsHomeomorph (fun x : Pencil.PB (G.fOpen U) G.s => (G.pOpen U).pt x.val.1) :=
  Pencil.homeo_PB (G.fOpen U).continuous (G.trivial' hU) G.s

end TameFamily

end OAI.NumberTheory.Transcendence.MumfordTate.M
