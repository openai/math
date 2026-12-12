module

public import OAI.NumberTheory.Transcendence.Geo.Along.Basic
public import OAI.NumberTheory.Transcendence.Geo.Spread.CellExamples
public import OAI.NumberTheory.Transcendence.Geo.Point.Rational

/-! # Spreading out along-maps to fixed targets -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread
open Cell

universe u
variable {I : Type u} [Preorder I] {c d : I} {S : Tower (WithTop I)}
  {B : Scheme.{u}} {b : ∀ i : Scope c, S.obj i.idx ⟶ B}

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local simp] SFT.forget_obj' SFT.baseChangeFunctor_obj'

variable {ι : Type} [Fintype ι] {p : ι → ℤ}
  {X : ∀ i : Scope c, CellData (SFT (S.obj i.idx)) ι p}
  (UX : UnifCell S X) {i j : Scope c}

namespace UnifCell

def stepAlong (h : i ≤ j) :
    Along (X j).cell (X i).cell (S.map (Scope.mono_idx h)) :=
  ⟨(UX.iso h).hom⟩

lemma isCart_stepAlong (h : i ≤ j) : (UX.stepAlong h).IsCart :=
  (UX.iso h).isIso_hom

lemma stepAlong_spot (h : i ≤ j) (a) :
    (UX.stepAlong h).base.Spot a a (FreeAbelianGroup.of ((UX.term a).cart h).hom) :=
  (Along.base_spot (f := UX.stepAlong h) (UX.spot h a)).congr
    (by rw [Along.downZ_of]; exact congrArg _ (SFT.Cart.iso_hom ..))

variable {κ : Type} [Fintype κ] {q : κ → ℤ}
  {Y : ∀ i : Scope c, CellData (SFT (S.obj i.idx)) κ q} {UY : UnifCell S Y} {UX}

lemma Hom.step_comm {f : ∀ i, (X i).cell ⟶ (Y i).cell}
    (hf : UX.Hom UY f) (h : i ≤ j) :
    (UX.stepAlong h).Comm (UY.stepAlong h) (f j) (f i) :=
  Along.comm_iff_hom.mpr (hf.natural h).symm

end UnifCell

namespace FixedBase
variable (hb : FixedBase S b)

lemma zHom_baseChange {A D : SFT B} (f : A ⟶ℤ D) (ha : IsFP A.π) (hd : IsFP D.π) :
    (hb.baseChange A ha).ZHom (hb.baseChange D hd)
      (fun i => ZArrow.mapZ (SFT.baseChangeFunctor (b i)) f) := by
  induction f using FreeAbelianGroup.induction_on with
  | zero => simp only [ZArrow.mapZ_zero]; exact .zero
  | of f => simp only [ZArrow.mapZ_of]; exact .of (hb.hom_baseChange ..)
  | add _ _ h k => simp only [ZArrow.mapZ_add]; exact .add h k
  | neg _ h => simp only [ZArrow.mapZ_neg]; exact .neg h

variable (Y : Cell (SFT B)) (fp : ∀ a, IsFP (Y.X a).π)

def unifCell (fp : ∀ a, IsFP (Y.X a).π) :
    UnifCell S (fun i => CellData.of (Y.bch (b i))) where
  term a := hb.baseChange _ (fp a)
  z _ _ := hb.zHom_baseChange ..

lemma stepAlong_bc (h : i ≤ j) :
    ((hb.unifCell Y fp).stepAlong h).base ≫ (Y.bc (b i)).base = (Y.bc (b j)).base := by
  ext a
  refine (((hb.unifCell Y fp).stepAlong_spot h a).comp (Along.bc_base_spot ..)).compare
    (Along.bc_base_spot ..) ?_ _
  rw [ZArrow.of_comp_of]
  exact congrArg _ (hb.unif_comp _ (fp a) h)


lemma desc_step {UX : UnifCell S X}  (g : ∀ i, (X i).cell ⟶ Y.bch (b i))
    (hg : UX.Hom (hb.unifCell Y fp) g) (h : i ≤ j) :
    (UX.stepAlong h).comp' (C := Y) ⟨g i⟩ _ (hb h) = ⟨g j⟩ := by
  apply Along.base_injective
  rw [Along.comp'_base, ← Along.bc_fac_base (B := Y) (u := b i)]
  symm
  rw [← Along.bc_fac_base (B := Y) (u := b j)]
  exact ((bareMap (g j)) ≫= (hb.stepAlong_bc Y fp h).symm).trans
    ((hg.step_comm h).base_assoc _)

include fp
lemma desc_stage [IsDirectedOrder I] [S.Good] (f : Along (X ⊤).cell Y (b ⊤)) :
    From c fun d h =>
      ∃ g : Along (X ((⊥ : Scope d).up h)).cell Y (b ((⊥ : Scope d).up h)),
        (UX.stepAlong le_top).comp' g _ (hb le_top) = f := by
  refine (UX.spread_hom (hb.unifCell Y fp) f.hom).mono ?_
  rintro d h ⟨g,hg⟩
  have he := (hb.res h).desc_step Y fp (UX := UX.res h) g.val hg
    (le_top (a := (⊥ : Scope d)))
  exact ⟨_, he⟩

end FixedBase

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

def algBase (i : WithTop (Finset L)) : (RingTower.alg K L).spec.obj i ⟶ Sp K :=
  WithTop.recTopCoe (Sp.map (algebraMap K L))
    (fun s => Sp.map (algebraMap K (IntermediateField.adjoin K (s : Set L)))) i

lemma algBase_natural {i j} (h : i ≤ j) :
    (RingTower.alg K L).spec.map h ≫ algBase K L i = algBase K L j := by
  induction i using WithTop.recTopCoe with
  | top => obtain rfl := top_le_iff.mp h; rw [Tower.map_refl, Category.id_comp]
  | coe i =>
    induction j using WithTop.recTopCoe with
    | top =>
      exact (Sp.map_comp ..).symm
    | coe j =>
      exact (Sp.map_comp ..).symm

open Filter

variable {K L}

/-- A cell and a finite collection of along-maps to base-field cells
descend to all sufficiently large stages. -/
theorem along_descends_alg [BasicFacts.{u}] {J : Type*} [Finite J]
    {X : Cell (SchFT L)} {Y : J → Cell (SchFT K)}
    (f : ∀ j, Along X (Y j) (Sp.map (algebraMap K L))) :
    ∀ᶠ d : Finset L in atTop,
      let D := IntermediateField.adjoin K (d : Set L)
      ∃ (Z : Cell (SchFT D)) (a : Along X Z (Sp.map D.val.toRingHom)),
        a.IsCart ∧ ∀ j, ∃ b : Along Z (Y j) (Sp.map (algebraMap K D)),
          a.comp' b _ (algBase_natural K L (i := d) le_top) = f j := by
  let S := (RingTower.alg K L).spec
  obtain ⟨c,x,⟨U⟩⟩ := (spread_cell S X (fun i => sft_fp (X.X i))).exists
  have hb : FixedBase S (fun i : Scope c => algBase K L i.idx) :=
    fun _ _ _ => algBase_natural ..
  have h := From.all (fun j => hb.desc_stage U (Y j) (fun i => sft_fp ((Y j).X i)) (f j))
  refine From.start c (h.mono ?_)
  intro d u hd
  exact ⟨_, U.stepAlong (i := (⊥ : Scope d).up u) le_top, U.isCart_stepAlong _, hd⟩

theorem along_pair_descends_nf [BasicFacts.{0}] {L : Type} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {X : Cell (SchFT L)} {Y Y' : Cell (SchFT ℚ)}
    (f : Along X Y (Sp.map (algebraMap ℚ L)))
    (f' : Along X Y' (Sp.map (algebraMap ℚ L))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (u : K →+* L) (Z : Cell (SchFT K)) (a : Along X Z (Sp.map u))
      (b : Along Z Y (Sp.map (algebraMap ℚ K)))
      (b' : Along Z Y' (Sp.map (algebraMap ℚ K))),
      a.IsCart ∧ a.comp' b _ (Subsingleton.elim ..) = f ∧
        a.comp' b' _ (Subsingleton.elim ..) = f' := by
  let t : Bool → Cell (SchFT ℚ) := fun i => if i then Y' else Y
  let ff : ∀ i, Along X (t i) (Sp.map (algebraMap ℚ L)) := Bool.rec f f'
  obtain ⟨d,Z,a,ha,he⟩ := (along_descends_alg ff).exists
  obtain ⟨b,hb⟩ := he false
  obtain ⟨b',hb'⟩ := he true
  exact ⟨_, _, @NumberField.mk _ _ inferInstance (RingTower.finite_alg ℚ L d),
    _, Z, a, b, b', ha, hb, hb'⟩

end OAI.NumberTheory.Transcendence.Spread
