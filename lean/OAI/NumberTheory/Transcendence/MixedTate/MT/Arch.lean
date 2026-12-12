module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Frames
public import OAI.NumberTheory.Transcendence.MixedTate.MT.BettiTensor

/-!
# Realization on motives

Simultaneous realization in systems at all embeddings, in chosen
frames. On morphisms, via the action on rational Betti cohomology.
Thus cohomological and with Betti tensor operations.
-/

@[expose] public section
noncomputable section

open CategoryTheory Pretriangulated MonoidalCategory AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups MumfordTate DAgm

namespace Arch

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {M N P : DAgm k} {A B : Cell (SmFT k)} (i : ℤ)

variable [ArchTheory]

def pack (i : ℤ) (M : DAgm k) : Pack M.stripped i := .any ..

abbrev frames (i : ℤ) (M : DAgm k) (s) := (pack i M).r s
abbrev b (i : ℤ) (M : DAgm k) (s) := (pack i M).b s
abbrev H (i : ℤ) (M : DAgm k) := (pack i M).obj

variable [BettiDescent]


abbrev mat (f : M ⟶ N) (s) := bm (b i M s) (b i N s) (pullB s ℚ i f)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
lemma mat_comp (f : M ⟶ N) (g : N ⟶ P) (s) :
    mat i (f ≫ g) s = mat i g s * mat i f s := by
  rw [mat, pullB_comp]; exact bm_comp ..

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
lemma mat_id (s) : mat i (𝟙 M) s = 1 := by rw [mat, pullB_id, bm_id]

private def cell (f : A ⟶ B) : H i ((Q k).obj A) ⟶ H i ((Q k).obj B) :=
  Pack.pull _ _ (Cell.mapMap (SmFT.forget k) f)

private lemma cell_b (f : A ⟶ B) (s) :
    (cell i f).b s = mat i ((Q k).map f) s := by
  rw [mat, pullB_Q]
  exact Pack.pull_b ..

theorem ad (f : M ⟶ N) : Folio.Admissible (H i M) (H i N) (mat i f) := by
  suffices ∃ g : H i M ⟶ H i N, ∀s, g.b s = mat i f s by
    obtain ⟨g, e⟩ := this; rw [← funext e]; exact g.ok
  induction f using map_induction with
  | map f => exact ⟨cell i f, cell_b i f⟩
  | inv f h =>
    have : IsIso (cell i f) := (Folio.isIso_iff _).mpr fun s => by
      rw [cell_b]
      exact bij_bm _ _ (pullB_bijective s ℚ i (qIso h).hom)
    refine ⟨inv (cell i f), fun s => mat_cancel_right (Folio.bij (cell i f) s).2 ?_⟩
    rw [← Folio.b_comp, IsIso.hom_inv_id, Folio.b_id, cell_b]
    erw [← mat_comp i (qIso h).hom, Iso.hom_inv_id, mat_id]
  | comp _ _ hf hg =>
    obtain ⟨u, eu⟩ := hf
    obtain ⟨v, ev⟩ := hg
    exact ⟨u ≫ v, fun _ => by rw [Folio.b_comp, eu, ev, mat_comp]⟩

/-- Simultaneous realization in degree i. -/
@[implicit_reducible] def realize (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (i : ℤ) : DAgm k ⥤ Folio k where
  obj := H i
  map f := ⟨_, ad i f⟩
  map_id _ := Folio.ext (mat_id i)
  map_comp f g := Folio.ext (mat_comp i f g)

lemma map_b (f : M ⟶ N) (s) :
    ((realize k i).map f).b s = bm (b i M s) (b i N s) (pullB s ℚ i f) := rfl

instance : (realize k i).Additive where
  map_add := by intros; apply Folio.ext; intro; rw [Folio.b_add, map_b, map_b, map_b, pullB_add, bm_add]

omit [BettiDescent] in
theorem absolute [HComparisonTheorem] (M N : DAgm k) :
    (H i M).Absolute (H i N) :=
  Pack.absolute ..

omit [BettiDescent] in
theorem fresh (M : DAgm k) : (H i M).Fresh :=
  Pack.fresh ..

def cellIso {X : Cell (SchFT k)} (x : Pack X i) (e : M.stripped ≅ X) : H i M ≅ x.obj :=
  Pack.iso _ x e

omit [BettiDescent] in
lemma single_iso {X : Cell (SchFT k)} {s : k →+* ℂ}
    {n : Type} [DecidableEq n] [Fintype n]
    (e : M.stripped ≅ X) (r : X.Frames s i n) :
    ((H i M).sys s).Isomorphic r.hsys.dual :=
  Pack.single_iso _ e r

lemma map_iso (f : M ⟶ N) (h : ∀s : k →+* ℂ, Function.Bijective (pullB s ℚ i f)) :
    IsIso ((realize k i).map f) :=
  (Folio.isIso_iff _).mpr fun s => bij_bm _ _ (h s)

lemma short {t : Triangle (DAgm k)} (ht : t ∈ distTriang (DAgm k))
    (p : ∀s, t.obj₁.PureB s ℚ i) (q : ∀s, t.obj₃.PureB s ℚ i) :
    Folio.Short ((realize k i).map t.mor₁) ((realize k i).map t.mor₂) :=
  fun s => ses_bm _ _ _ (injective_pullB₂ s ℚ ht (p s))
    (surjective_pullB₁ s ℚ ht (q s)) (exact_pullB_pullB s ℚ i ht)

variable {i} {j d : ℤ}

def shift (M : DAgm k) (h : d+i=j) : H i M ≅ H j (M⟦d⟧) :=
  (pack i M).shift (.any _ _) h ≪≫
    (cellIso _ _ (M.cell.mapShiftIso (SmFT.forget k) d)).symm

/-- Tensor operations (oplax). -/
def unit : H 0 (𝟙_ (DAgm k)) ≅ folioUnit k :=
  cellIso _ (Pack.unit k) (Cell.mapSingleIso (SmFT.forget k) _) ≪≫ Pack.unitIso

omit [BettiDescent] in
lemma unit_b (s : k →+* ℂ) :
    unit.hom.b s = bm (b _ _ s) (.singleton Unit ℚ) (unitB s ℚ).toLinearMap := by
  rw [unit, Iso.trans_hom, Folio.b_comp, Pack.unitIso_b]
  erw [Matrix.one_mul]
  let e : (𝟙_ (DAgm k)).stripped ≅ 𝟙_ (Cell _) :=
    Cell.mapSingleIso (SmFT.forget k) _
  change (Pack.pull _ (Pack.unit k) e.hom).b s = _
  rw [Pack.pull_b]
  ext i j
  rw [bm, bm, Matrix.transpose_apply, Matrix.transpose_apply,
    LinearMap.toMatrixOver_apply, LinearMap.toMatrixOver_apply, Basis.singleton_apply]
  erw [Cell.unitFrames_b_apply]
  rfl

def cross (M N : DAgm k) (h : i+j=d) : H d (M ⊗ N) ⟶ (H i M).tens (H j N) :=
  Pack.pull _ (.any _ _) (Cell.mapMu (SmFT.forget k) M.cell N.cell).inv ≫
    Pack.cross _ _ _ h

omit [BettiDescent] in
lemma cross_b (h : i+j=d) (s) :
    (cross M N h).b s = bm (b d (M ⊗ N) s) ((b i M s).tensorProduct (b j N s))
      (TensorProduct.lift (crossB s ℚ h)) := by
  rw [cross, Folio.b_comp, Pack.pull_b, Pack.cross_b]
  erw [← bm_comp]
  congr 1
  ext x y
  rfl

omit [BettiDescent] in
lemma cross_isIso [Cell.KunB] (h : i+j=d) (p : ∀s, M.PureB s ℚ i ∨ N.PureB s ℚ j) :
    IsIso (cross M N h) := (Folio.isIso_iff _).mpr fun s => by
  rw [cross_b]
  apply bij_bm
  have : TensorProduct.lift (crossB s ℚ h) = (crossIso s ℚ h (p s)).toLinearMap := by
    ext
    simp [crossIso_tmul]
  rw [this]
  exact LinearEquiv.bijective _

end Arch

end OAI.NumberTheory.Transcendence.MixedTate.MT
