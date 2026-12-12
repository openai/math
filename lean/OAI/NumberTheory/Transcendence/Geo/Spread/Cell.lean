module

public import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map

/-! # Spreading out cells

Result: `cell_descends`. The proof actually spreads cells uniformly,
with a fixed index type and degree function. We use the unbundled
`CellData` to keep indices definitionally constant.
We can then also spread cell maps uniformly and detect equality at the apex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Spread

open Filter CategoryTheory AlgebraicGeometry
open ZArrow
universe u
variable {I : Type u} [Preorder I] {c d : I} {S : Tower (WithTop I)}

namespace Unif
open FreeAbelianGroup
variable {X Y Z : ∀ i : Scope c, SFT (S.obj i.idx)}

/-- Uniform sequence of Z-arrows: sums of uniform sequences of arrows. -/
inductive ZHom (UX : Unif S X) (UY : Unif S Y) : ((i : Scope c) → X i ⟶ℤ Y i) → Prop
  | zero : ZHom UX UY (fun _ => 0)
  | of {f} : UX.Hom UY f → ZHom UX UY (fun i => FreeAbelianGroup.of (f i))
  | add {f g} : ZHom UX UY f → ZHom UX UY g → ZHom UX UY (fun i => f i + g i)
  | neg {f} : ZHom UX UY f → ZHom UX UY (fun i => -f i)

variable {UX : Unif S X} {UY : Unif S Y} {UZ : Unif S Z}
variable {f g : ∀ i, X i ⟶ℤ Y i}


theorem ZHom.res (hf : UX.ZHom UY f) (h : c ≤ d) :
    (UX.res h).ZHom (UY.res h) (fun i => f (i.up h)) := by
  induction hf with
  | zero => exact .zero
  | of h' => exact .of (h'.res h)
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | neg _ h₁ => exact .neg h₁

theorem ZHom.sum {ι : Type*} [Fintype ι] {f : ι → ∀ i, X i ⟶ℤ Y i}
    (hf : ∀ j, UX.ZHom UY (f j)) : UX.ZHom UY (fun i => ∑ j, f j i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp; exact .zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (hf j) ih

theorem ZHom.comp {k : ∀ i, Y i ⟶ℤ Z i} (hf : UX.ZHom UY f) (hk : UY.ZHom UZ k) :
    UX.ZHom UZ (fun i => ZArrow.comp (f i) (k i)) := by
  induction hf with
  | zero => simp; exact .zero
  | add _ _ v w => simp; exact .add v w
  | neg _ v => simp; exact .neg v
  | of h =>
    induction hk with
    | zero => simp; exact .zero
    | add _ _ v w => simp; exact .add v w
    | neg _ v => simp; exact .neg v
    | of h' => simp; exact .of (h.comp h')


/-- Iso to the base change at a later index. -/
def iso (UX : Unif S X) {i j : Scope c} (h : i ≤ j) :
    X j ≅ (SFT.baseChangeFunctor (S.map (Scope.mono_idx h))).obj (X i) :=
  (UX.cart h).iso ((X i).cart _)

theorem ZHom.iso_natural (hf : UX.ZHom UY f) {i j : Scope c} (h : i ≤ j) :
    ZArrow.comp (FreeAbelianGroup.of (UX.iso h).hom)
      (mapZ (SFT.baseChangeFunctor (S.map (Scope.mono_idx h))) (f i)) =
    ZArrow.comp (f j) (FreeAbelianGroup.of (UY.iso h).hom) := by
  induction hf with
  | zero => simp only [mapZ_zero, ZArrow.zero_comp, ZArrow.comp_zero]
  | add _ _ v w => simp only [mapZ_add, ZArrow.add_comp, ZArrow.comp_add, v, w]
  | neg _ v => simp only [mapZ_neg, ZArrow.neg_comp, ZArrow.comp_neg, v]
  | of hf =>
    simp only [mapZ_of, of_comp_of]
    exact congrArg FreeAbelianGroup.of ((hf h).iso_natural (SFT.comm_baseChange ..)).symm

variable [IsDirectedOrder I] [S.Good]

theorem spread_z (UX : Unif S X) (UY : Unif S Y) (z : X ⊤ ⟶ℤ Y ⊤) :
    From c fun d h => Lifts (fun i : Scope d => X (i.up h) ⟶ℤ Y (i.up h)) z
      ((UX.res h).ZHom (UY.res h)) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact .of_forall fun _ _ => .intro _ rfl .zero
  | of a =>
    refine (UX.spread_hom UY a).mono ?_
    rintro _ _ ⟨f, hf⟩
    exact .intro _ rfl (.of hf)
  | neg a ih =>
    refine ih.mono ?_
    rintro _ _ ⟨f, hf⟩
    exact .intro _ rfl (.neg hf)
  | add a b ha hb =>
    refine (ha.and hb).mono ?_
    rintro _ _ ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    exact .intro _ rfl (.add hf hg)


/-- Equality of formal sums spreads out — choose representatives for
uniformly liftable arrows at the apex, and extend linearly. -/
theorem ZHom.eq (hf : UX.ZHom UY f) (hg : UX.ZHom UY g) (h : f ⊤ = g ⊤) :
    ∀ᶠ i in stages (Scope c), f i = g i := by
  classical
  let P (a : X ⊤ ⟶ Y ⊤) := ∃ b, UX.Hom UY b ∧ b ⊤ = a
  let r (i : Scope c) (a : X ⊤ ⟶ Y ⊤) : X i ⟶ℤ Y i :=
    if ha : P a then FreeAbelianGroup.of (ha.choose i) else 0
  have key {z} (hz : UX.ZHom UY z) :
      ∀ᶠ i in stages (Scope c), FreeAbelianGroup.lift (r i) (z ⊤) = z i := by
    induction hz with
    | zero => simp
    | add _ _ v w =>
      filter_upwards [v, w] with i vi wi
      rw [map_add, vi, wi]
    | neg _ v =>
      filter_upwards [v] with i vi
      rw [map_neg, vi]
    | @of b hb =>
      have h' : P (b ⊤) := ⟨b, hb, rfl⟩
      filter_upwards [h'.choose_spec.1.eq hb h'.choose_spec.2] with i hi
      rw [lift_apply_of]
      dsimp only [r]
      rw [dite_eq_left h', hi]
  filter_upwards [key hf, key hg] with i fi gi
  rw [← fi, h, gi]

end Unif


/-- A cell with given indices and degrees. -/
structure CellData (C : Type*) [Category C] (ι : Type) [Fintype ι] (deg : ι → ℤ) where
  X : ι → C
  d (i j : ι) : X i ⟶ℤ X j
  d_deg (i j : ι) : deg i ≠ deg j + 1 → d i j = 0
  dd (i k : ι) : ∑ j, comp (d i j) (d j k) = 0

variable {ι : Type} [Fintype ι] {p : ι → ℤ}

abbrev CellData.cell {C : Type*} [Category C] (x : CellData C ι p) : Cell C :=
  { x with ι := ι, deg := p }

abbrev CellData.of {C : Type*} [Category C] (X : Cell C) : CellData C X.ι X.deg :=
  { X with }

variable (S)

/-- Uniform structure on a sequence of cells with the same indices and degrees. -/
structure UnifCell (X : ∀ i : Scope c, CellData (SFT (S.obj i.idx)) ι p) where
  term (a : ι) : Unif S (fun i => (X i).X a)
  z (a b : ι) : (term a).ZHom (term b) (fun i => (X i).d a b)

theorem spread_cell [Nonempty I] [IsDirectedOrder I] [S.Good] [BasicFacts.{u}]
    (X : Cell (SFT (S.obj ⊤))) (fp : ∀ a, IsFP (X.X a).π) :
    ∀ᶠ c in atTop,
      Lifts (fun i : Scope c => CellData (SFT (S.obj i.idx)) X.ι X.deg) (CellData.of X)
        (fun Y => Nonempty (UnifCell S Y)) := by
  obtain ⟨c, hc⟩ := (eventually_all.mpr (fun a => spread_obj S (X.X a) (fp a))).exists
  choose Y hY using hc
  let U a := (hY a).some
  obtain ⟨d, h, hd⟩ := (From.all (fun a => From.all (fun b =>
    (U a).spread_z (U b) (X.d a b)))).exists
  choose z hz using hd
  have deg : ∀ᶠ i in stages (Scope d), ∀ a b, X.deg a ≠ X.deg b + 1 → (z a b).val i = 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun hab => (hz a b).eq .zero (X.d_deg _ _ hab)
  have dd : ∀ᶠ i in stages (Scope d), ∀ a b,
      ∑ e, comp ((z a e).val i) ((z e b).val i) = 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      (Unif.ZHom.sum (fun e => (hz a e).comp (hz e b))).eq .zero (X.dd a b)
  refine From.start d ((deg.and dd).from_scope.mono ?_)
  intro k g hk
  exact .intro
    (fun i => ⟨_, fun a b => (z a b).val (i.up g), (hk i).1, (hk i).2⟩)
    rfl ⟨⟨fun a => (U a).res (h.trans g), fun a b => (hz a b).res g⟩⟩


namespace UnifCell

variable {κ : Type} [Fintype κ] {q : κ → ℤ}
variable {S} {X : ∀ i : Scope c, CellData (SFT (S.obj i.idx)) ι p}
  {Y : ∀ i : Scope c, CellData (SFT (S.obj i.idx)) κ q}
variable (UX : UnifCell S X) (UY : UnifCell S Y)

def res (h : c ≤ d) : UnifCell S (fun i : Scope d => X (i.up h)) where
  term a := (UX.term a).res h
  z a b := (UX.z a b).res h

def Hom (f : ∀ i, (X i).cell ⟶ (Y i).cell) : Prop :=
  ∀ a b, (UX.term a).ZHom (UY.term b) (fun i => (f i).f a b)

def iso {i j : Scope c} (h : i ≤ j) : (X j).cell ≅
    (X i).cell.map (SFT.baseChangeFunctor (S.map (Scope.mono_idx h))) :=
  Cell.diagIso (.refl ι)
    (fun a => FreeAbelianGroup.of ((UX.term a).iso h).hom)
    (fun a => FreeAbelianGroup.of ((UX.term a).iso h).inv)
    (fun _ => rfl)
    (fun a b => (UX.z a b).iso_natural h)
    (fun a => (of_comp_of ..).trans (congrArg _ ((UX.term a).iso h).hom_inv_id))
    (fun a => (of_comp_of ..).trans (congrArg _ ((UX.term a).iso h).inv_hom_id))

theorem spot {i j : Scope c} (h : i ≤ j) (a : ι) :
    Cell.Hom.Spot (UX.iso h).hom a a (FreeAbelianGroup.of ((UX.term a).iso h).hom) := by
  unfold iso
  apply Cell.diagIso_hom_spot


namespace Hom

variable {UX UY} {f g : ∀ i, (X i).cell ⟶ (Y i).cell} (hf : UX.Hom UY f)
include hf

theorem res (h : c ≤ d) : (UX.res h).Hom (UY.res h) (fun i => f (i.up h)) :=
  fun a b => (hf a b).res h

theorem comp {ρ : Type} [Fintype ρ] {r : ρ → ℤ}
    {Z : ∀ i : Scope c, CellData (SFT (S.obj i.idx)) ρ r}
    {UZ : UnifCell S Z} {k : ∀ i, (Y i).cell ⟶ (Z i).cell}
    (hk : UY.Hom UZ k) : UX.Hom UZ (fun i => f i ≫ k i) := by
  intro a b
  have h := Unif.ZHom.sum (fun e => (hf a e).comp (hk e b))
  exact h

theorem natural {i j : Scope c} (h : i ≤ j) :
    (UX.iso h).hom ≫ Cell.mapMap _ (f i) = f j ≫ (UY.iso h).hom := by
  apply Cell.Hom.ext
  intro a b
  rw [(UX.spot h a).post, (UY.spot h b).pre]
  exact (hf a b).iso_natural h

theorem eq [IsDirectedOrder I] [S.Good] (hg : UX.Hom UY g) (h : f ⊤ = g ⊤) :
    ∀ᶠ i in stages (Scope c), f i = g i := by
  have : ∀ᶠ i in stages (Scope c), ∀ a : ι, ∀ b : κ, (f i).f a b = (g i).f a b :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      (hf a b).eq (hg a b) (by rw [h])
  exact this.mono fun _ h' => Cell.Hom.ext h'

end Hom


variable [IsDirectedOrder I] [S.Good]

include UX in
theorem spread (P : MorphismProperty Scheme.{u}) [Spreads P] (h : ∀ a, P ((X ⊤).X a).π) :
    ∀ᶠ i in stages (Scope c), ∀ a, P ((X i).X a).π :=
  eventually_all.mpr fun a => (UX.term a).spread P (h a)

theorem spread_hom (f : (X ⊤).cell ⟶ (Y ⊤).cell) :
    From c fun d h => Lifts
      (fun i : Scope d => (X (i.up h)).cell ⟶ (Y (i.up h)).cell) f
      ((UX.res h).Hom (UY.res h)) := by
  refine (From.all fun a => From.all fun b =>
    (UX.term a).spread_z (UY.term b) (f.f a b)).bind ?_
  intro d h hd
  choose z hz using hd
  have deg : ∀ᶠ i in stages (Scope d), ∀ a b, p a ≠ q b → (z a b).val i = 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun hab => (hz a b).eq .zero (f.f_deg _ _ hab)
  have comm : ∀ᶠ i in stages (Scope d), ∀ a b,
      ∑ e, comp ((z a e).val i) ((Y (i.up h)).d e b) =
      ∑ e, comp ((X (i.up h)).d a e) ((z e b).val i) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
    (Unif.ZHom.sum (fun e => (hz a e).comp ((UY.z e b).res h))).eq
      (Unif.ZHom.sum (fun e => ((UX.z a e).res h).comp (hz e b))) (f.comm a b)
  refine (deg.and comm).from_scope.mono ?_
  intro k g hk
  exact .intro
    (fun i => ⟨fun a b => (z a b).val (i.up g), (hk i).1, (hk i).2⟩)
    rfl (fun a b => (hz a b).res g)

end UnifCell

/-- Cells at the apex descend to sufficiently late stages. -/
theorem cell_descends [Nonempty I] [IsDirectedOrder I] [S.Good] [BasicFacts.{u}]
    (X : Cell (SFT (S.obj ⊤))) (fp : ∀ a, IsFP (X.X a).π)
    (P : MorphismProperty Scheme.{u}) [Spreads P] (h : ∀ a, P (X.X a).π) :
    ∀ᶠ c : I in atTop, ∃ Y : Cell (SFT (S.obj ↑c)),
      (∀ a, P (Y.X a).π) ∧
      Nonempty (X ≅ Y.map (SFT.baseChangeFunctor (S.map le_top))) := by
  obtain ⟨d, x, ⟨U⟩⟩ := (spread_cell S X fp).exists
  refine From.start d ((U.spread P h).from_scope.mono ?_)
  intro c hdc hc
  exact ⟨(x.val ((⊥ : Scope c).up hdc)).cell, hc ⊥,
    ⟨U.iso (le_top (a := (⊥ : Scope c).up hdc))⟩⟩

end OAI.NumberTheory.Transcendence.Spread
