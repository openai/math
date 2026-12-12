module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.FrameModels
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.WeakPull

/-!
# A sparse test for a gauge

Compare `Gauge.Coords` in Geo.Gauge.Coords. Here, instead of matrices
already known to be invertible, we only check non-vanishing on Tate;
the input can also have sparser test data. We extend the operation
to all cells by pulling to smooth cells. A common refinement (weak
pullback) argument gives well-definedness there, even for refinements
only known to compute in one degree. We invoke GaugeRigidity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Cell Geo Matrix Module
open scoped Kronecker

variable {k : Type} [Field k]

structure Tile (s : k →+* ℂ) (X : Cell (SchFT k)) (i : ℤ) where
  n : Type
  [dec : DecidableEq n]
  [fin : Fintype n]
  b : X.BBasis s i n
  A : Matrix n n ℂ

attribute [instance] Tile.dec Tile.fin

structure GaugeTest (s : k →+* ℂ) where
  has {X : Cell (SchFT k)} {i : ℤ} (x : Tile s X i) : Prop
  enough (X : Cell (SchFT k)) (hX : Soft X) (i : ℤ) :
    ∃ x : Tile s X i, has x
  pull {X Y : Cell (SchFT k)} {i : ℤ} (f : X ⟶ Y)
    {x : Tile s X i} {y : Tile s Y i}
    (hx : has x) (hy : has y) :
    pullMat s f y.b x.b * y.A = x.A * pullMat s f y.b x.b
  shift {X : Cell (SchFT k)} (hX : Soft X)
    {t i j : ℤ} (h : t+j=i) :
    ∃ (x : Tile s X j) (y : Tile s (X.shift t) i),
      has x ∧ has y ∧
      shiftMat s h y.b x.b * y.A = x.A * shiftMat s h y.b x.b
  cross {X Y : Cell (SchFT k)} (hX : Soft X) (hY : Soft Y)
    {i j l : ℤ} (h : i+j=l) :
    ∃ (x : Tile s X i) (y : Tile s Y j) (z : Tile s (X ⊗ Y) l),
      has x ∧ has y ∧ has z ∧
      crossMat s h x.b y.b z.b * (x.A ⊗ₖ y.A) =
        z.A * crossMat s h x.b y.b z.b
  nonzero : ∃ z : Tile s (single (Gm k)) 1, has z ∧ z.A ≠ 0

variable {s : k →+* ℂ}
variable {X Y Z : Cell (SchFT k)} {i j l : ℤ}

def Tile.act (x : Tile s X i) : Module.End ℂ (X.HC s i) :=
  Matrix.toLin (x.b.baseChange ℂ) (x.b.baseChange ℂ) x.A

lemma Tile.repr_act (x : Tile s X i) :
    x.A = LinearMap.toMatrix (x.b.baseChange ℂ) (x.b.baseChange ℂ) x.act := by
  simp [Tile.act]

namespace GaugeTest

variable (G : GaugeTest s)

set_option maxRecDepth 2000 in
lemma act_pull (f : X ⟶ Y)
    {x : Tile s X i} {y : Tile s Y i} (hx : G.has x) (hy : G.has y) (u) :
    pullC s i f (y.act u) = x.act (pullC s i f u) := by
  have h := G.pull f hx hy
  rw [pullMat_eq, x.repr_act, y.repr_act, LinearMap.toMatrix_square_iff] at h
  exact h u

open Function (Injective Bijective)

section Transfer

variable [HBFinite] (s : k →+* ℂ)

private lemma inj (f : X ⟶ Y) :
    Injective (pullC s i f) ↔ Injective (pullB (Sp.pt s) ℂ i f) := by
  rw [← (X.toBC s i).injective.of_comp_iff (pullC s i f),
    ← Injective.of_comp_iff' (pullB (Sp.pt s) ℂ i f) (Y.toBC s i).bijective]
  apply eq_iff_iff.mp
  congr 1
  exact funext fun u => toBC_pullC s f u

private lemma bij (f : X ⟶ Y) :
    Bijective (pullC s i f) ↔ Bijective (pullB (Sp.pt s) ℂ i f) := by
  rw [← (X.toBC s i).bijective.of_comp_iff' (pullC s i f),
    ← Bijective.of_comp_iff (pullB (Sp.pt s) ℂ i f) (Y.toBC s i).bijective]
  apply eq_iff_iff.mp
  congr 1
  exact funext fun u => toBC_pullC s f u

private lemma span (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : Injective (pullC s i f)) :
    ∃ (W : Cell (SchFT k)) (a : W ⟶ X) (b : W ⟶ Y),
      Injective (pullC s i b) ∧
      ∀ u, pullC s i a (pullC s i f u) = pullC s i b (pullC s i g u) := by
  rw [inj] at hf
  obtain ⟨W,a,b,hb,e⟩ :=
    exists_cover_pull (Betti.via (SFT.anFunctor (Sp.pt s)) ℂ) i f g hf
  refine ⟨_, a,b,(inj s _).mpr hb, fun u => (W.toBC s i).injective ?_⟩
  rw [← pullC_comp, ← pullC_comp, toBC_pullC, toBC_pullC]
  exact DFunLike.congr_fun e _

private lemma pull_shift {t : ℤ} (f : X ⟶ Y) (h : t+j=i) (u) :
    pullC s j f (Y.shiftC s h u) = X.shiftC s h (pullC s i (shiftMap f t) u) := by
  apply (X.toBC s _).injective
  rw [toBC_pullC, toBC_shiftC, toBC_shiftC, toBC_pullC]
  exact (shiftS_pullS ..).symm

private lemma pull_cross {W : Cell (SchFT k)} (f : X ⟶ Y) (g : Z ⟶ W)
    (h : i+j=l) (u v) :
    pullC s l (f ⊗ₘ g) (crossC s h u v) =
      crossC s h (pullC s i f u) (pullC s j g v) := by
  apply ((X ⊗ Z).toBC s _).injective
  rw [toBC_pullC, toBC_crossC, toBC_crossC, toBC_pullC, toBC_pullC]
  exact pullS_crossS ..

end Transfer

variable [CharZero k] [SpreadKit]

lemma soft_chart (X : Cell (SchFT k)) (i : ℤ) :
    ∃ (U : Cell (SchFT k)) (f : U ⟶ X), Soft U ∧ Bijective (pullC s i f) := by
  obtain ⟨U,f,-,hU,h⟩ := Refine.SmoothAffineResolution.resolve X i
  exact ⟨_, f, hU, (bij s _).mpr (h _ ℂ i le_rfl)⟩

lemma extend (X : Cell (SchFT k)) (i : ℤ) :
    ∃ m : Module.End ℂ (X.HC s i),
      ∀ {Y : Cell (SchFT k)} {y : Tile s Y i}, G.has y →
      ∀ (g : Y ⟶ X) u,
        pullC s i g (m u) = y.act (pullC s i g u) := by
  obtain ⟨U,f,hU,h⟩ := soft_chart (s := s) X i
  obtain ⟨x,hx⟩ := G.enough U hU i
  let e := LinearEquiv.ofBijective _ h
  let m := e.symm.toLinearMap ∘ₗ x.act ∘ₗ e.toLinearMap
  refine ⟨m, ?_⟩
  intro Y y hy g u
  have he : pullC s i f (m u) = x.act (pullC s i f u) := e.apply_symm_apply _
  obtain ⟨W,a,b,hb,hs⟩ := span s f g h.1
  obtain ⟨V,c,hV,hc⟩ := soft_chart (s := s) W i
  obtain ⟨z,hz⟩ := G.enough V hV i
  apply hb
  rw [← hs, he]
  apply hc.1
  rw [← pullC_comp, ← pullC_comp _ c b, G.act_pull _ hz hx, G.act_pull _ hz hy,
    pullC_comp, pullC_comp, hs]

def act (X : Cell (SchFT k)) (i : ℤ) : Module.End ℂ (X.HC s i) :=
  (G.extend X i).choose

lemma act_tile {x : Tile s X i} (hx : G.has x) (f : X ⟶ Y) (u) :
    pullC s i f (G.act Y i u) = x.act (pullC s i f u) :=
  (G.extend Y i).choose_spec hx f u

lemma act_eq {x : Tile s X i} (hx : G.has x) :
    x.act = G.act X i := by
  refine LinearMap.ext fun u => ?_
  simpa only [pullC_id] using (G.act_tile hx (𝟙 X) u).symm

lemma act_natural (f : X ⟶ Y) (u) :
    pullC s i f (G.act Y i u) = G.act X i (pullC s i f u) := by
  obtain ⟨U,g,hU,h⟩ := soft_chart (s := s) X i
  obtain ⟨x,hx⟩ := G.enough U hU i
  apply h.1
  rw [← pullC_comp, G.act_tile hx, G.act_tile hx, pullC_comp]

set_option maxRecDepth 2000 in
lemma act_shift {t : ℤ} (h : t+j=i) (u) :
    X.shiftC s h (G.act _ i u) = G.act X j (X.shiftC s h u) := by
  obtain ⟨U,g,hU,hg⟩ := soft_chart (s := s) X j
  apply hg.1
  rw [pull_shift, G.act_natural, G.act_natural, pull_shift]
  obtain ⟨x,y,hx,hy,e⟩ := G.shift hU h
  rw [x.repr_act, y.repr_act, G.act_eq hx, G.act_eq hy, shiftMat_eq,
    LinearMap.toMatrix_square_iff] at e
  exact e _

variable [Betti.AnRegular]

lemma soft_global (X : Cell (SchFT k)) :
    ∃ (U : Cell (SchFT k)) (f : U ⟶ X), Soft U ∧
      ∀ i, Injective (pullB (Sp.pt s) ℂ i f) := by
  obtain ⟨i,hi⟩ := (X.finite_support_HB (Sp.pt s) ℂ).bddAbove
  obtain ⟨U,f,-,hU,h⟩ := Refine.SmoothAffineResolution.resolve X i
  refine ⟨_, f, hU, fun j => ?_⟩
  by_cases hz : Subsingleton (X.HB (Sp.pt s) ℂ j)
  · exact fun _ _ _ => Subsingleton.elim ..
  · exact (h _ ℂ j (hi hz)).1

variable [KunB]

set_option maxRecDepth 2000 in
lemma act_cross (h : i+j=l) (u : X.HC s i) (v : Y.HC s j) :
    G.act _ l (crossC s h u v) = crossC s h (G.act X i u) (G.act Y j v) := by
  obtain ⟨U,f,hU,hf⟩ := soft_global (s := s) X
  obtain ⟨V,g,hV,hg⟩ := soft_global (s := s) Y
  apply (inj s _).mpr (pullB_tensorHom_injective _ _ _ _ hf hg l)
  rw [G.act_natural, pull_cross, pull_cross, G.act_natural, G.act_natural]
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := G.cross hU hV h
  rw [x.repr_act, y.repr_act, z.repr_act, G.act_eq hx, G.act_eq hy, G.act_eq hz,
    crossMat_eq, eq_comm, LinearMap.toMatrix_bilinear_square_iff] at e
  exact e _ _

omit [Betti.AnRegular] [KunB] in
lemma act_ne : ∃ u, G.act (single (Gm k)) 1 u ≠ 0 := by
  by_contra! h
  obtain ⟨z,hz,ne⟩ := G.nonzero
  rw [z.repr_act, G.act_eq hz,
    show G.act _ _ = 0 from LinearMap.ext h, map_zero] at ne
  exact ne rfl

lemma act_unit : G.act _ 0 (oneC s) = oneC s := by
  let b := (unitBBasis s).baseChange ℂ
  have eb : b () = oneC s := by
    rw [Basis.baseChange_apply, unitBBasis_apply]
    rfl
  let c := b.repr (G.act _ 0 (oneC s)) ()
  have he : G.act _ 0 (oneC s) = c • oneC s := by
    simpa only [c, Fintype.sum_unique, eb] using
      (b.sum_repr (G.act _ 0 (oneC s))).symm
  obtain ⟨u,hu⟩ := G.act_ne
  have h := G.act_cross (zero_add 1) (oneC s) u
  rw [he, map_smul, LinearMap.smul_apply, crossC_one_left, crossC_one_left,
    ← G.act_natural, ← map_smul] at h
  have h' := pullC_injective_of_iso s _ h
  rw [he, show c = 1 from smul_left_injective ℂ hu
    (h'.symm.trans (one_smul ℂ _).symm), one_smul]

def base : BaseGauge s where
  act := G.act
  pull _ _ _ := (G.act_natural ..).symm
  shift _ _ _ _ _ _ := (G.act_shift ..).symm
  cross := G.act_cross
  unit := G.act_unit

lemma chi_ne : G.base.chi ≠ 0 := by
  obtain ⟨u,h⟩ := G.act_ne
  change G.base.act _ _ u ≠ 0 at h
  intro e
  exact h (by rw [BaseGauge.act_Gm, e, zero_smul])

theorem satisfied [GaugeRigidity] :
    ∃ g : Gauge s,
      ∀ {X : Cell (SchFT k)} {i : ℤ} {x : Tile s X i},
      G.has x → (g.gl X i x.b).val = x.A := by
  refine ⟨G.base.toGauge G.chi_ne, ?_⟩
  intro X i x hx
  rw [x.repr_act, G.act_eq hx]
  rfl

end GaugeTest

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
