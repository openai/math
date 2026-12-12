module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.AffineTests
import OAI.NumberTheory.Transcendence.MixedTate.DA.Excision

/-!
# BG theory on affines

The exact sequence and weak Mayer–Vietoris condition in the
BG criterion, applied to a triangulated category receiving cells.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OAI.NumberTheory.Transcendence.DA

open MixedTate.BG Cell

variable {k : Type} [Field k] {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ]
  [Preadditive T] [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T]

variable (F : Cell (SmFT k) ⥤ T) [F.CommShift ℤ] {Z : T}


@[implicit_reducible] def theory (Z : T) : Theory k where
  H n A := (F.obj (single A.sp) ⟶ Z⟦n⟧)
  map f x := F.map (singleMap f.sp) ≫ x

abbrev sqMap (p : Patch k) := pairMap p.j.sp p.i.sp p.g.sp p.f.sp p.sp_sq

lemma mv_ungraded (e : ExactCell F) (iso : ∀ p : Patch k, IsIso (F.map (sqMap p)))
    (p : Patch k) (x : F.obj (single p.A.sp) ⟶ Z)
    (hi : F.map (singleMap p.i.sp) ≫ x = 0) (hf : F.map (singleMap p.f.sp) ≫ x = 0) :
    ∃ y : F.obj ((single p.V.sp).shift 1) ⟶ Z, ∀ (q : Patch k) (h : p.Hom q),
      F.map (shiftMap (singleMap h.V.sp) 1) ≫ y = 0 → F.map (singleMap h.A.sp) ≫ x = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, x = F.map (inCone (singleMap p.i.sp)) ≫ a :=
    Triangle.yoneda_exact₂ _ (e (singleMap p.i.sp)) x hi
  have z : F.map (inCone (singleMap p.j.sp)) ≫ F.map (sqMap p) ≫ a = 0 := by
    rw [← Category.assoc, ← F.map_comp]
    unfold sqMap pairMap
    rw [inCone_coneMap, F.map_comp, Category.assoc, ← ha, hf]
  obtain ⟨y,hy⟩ : ∃ y, F.map (sqMap p) ≫ a = F.map (πCone (singleMap p.j.sp)) ≫ y := by
    obtain ⟨y,w⟩ := Triangle.yoneda_exact₃ _ (e (singleMap p.j.sp)) (F.map (sqMap p) ≫ a) z
    let t := πCone (singleMap p.j.sp)
    let c : F.obj ((single p.V.sp).shift 1) ⟶ _ :=
      (F.commShiftIso (1 : ℤ)).hom.app (single p.V.sp)
    change _ = (F.map (-t) ≫ c) ≫ y at w
    rw [show -t = t ≫ (-𝟙 _) from by simp, F.map_comp, Category.assoc, Category.assoc] at w
    exact ⟨_,w⟩
  refine ⟨y,?_⟩
  intro q h eqy
  let l := pairMap q.j.sp p.j.sp h.V.sp h.B.sp (by rw [← Aff.comp_sp, ← Aff.comp_sp, h.j])
  let r := pairMap q.i.sp p.i.sp h.U.sp h.A.sp (by rw [← Aff.comp_sp, ← Aff.comp_sp, h.i])
  have sq : sqMap q ≫ r = l ≫ sqMap p := by
    unfold r l sqMap pairMap
    rw [coneMap_comp, coneMap_comp]
    simp only [← singleMap_comp, ← Aff.comp_sp, h.g, h.f]
  have j : l ≫ πCone _ = πCone _ ≫ shiftMap (singleMap h.V.sp) 1 := coneMap_πCone ..
  have yr : F.map r ≫ a = 0 := by
    rw [← cancel_epi (F.map (sqMap q)), comp_zero, ← Category.assoc, ← F.map_comp, sq,
      F.map_comp, Category.assoc, hy, ← Category.assoc, ← F.map_comp, j, F.map_comp,
      Category.assoc, eqy, comp_zero]
  have i : inCone _ ≫ r = singleMap h.A.sp ≫ inCone _ := inCone_coneMap ..
  rw [ha, ← Category.assoc, ← F.map_comp, ← i, F.map_comp, Category.assoc, yr, comp_zero]

lemma mv (e : ExactCell F) (iso : ∀ p : Patch k, IsIso (F.map (sqMap p)))
    (p : Patch k) {n : ℤ} (x : F.obj (single p.A.sp) ⟶ Z⟦n⟧)
    (hi : F.map (singleMap p.i.sp) ≫ x = 0) (hf : F.map (singleMap p.f.sp) ≫ x = 0) :
    ∃ (m : ℤ) (y : F.obj (single p.V.sp) ⟶ Z⟦m⟧), ∀ (q : Patch k) (h : p.Hom q),
      F.map (singleMap h.V.sp) ≫ y = 0 → F.map (singleMap h.A.sp) ≫ x = 0 := by
  obtain ⟨a,ha⟩ := mv_ungraded F e iso p x hi hf
  change F.obj ((single p.V.sp)⟦(1 : ℤ)⟧) ⟶ _ at a
  let i : Z⟦n⟧ ≅ Z⟦n - 1⟧⟦(1 : ℤ)⟧ := (shiftFunctorAdd' T _ _ _ (sub_add_cancel _ _)).app Z
  obtain ⟨y,hy⟩ := (shiftFunctor T (1 : ℤ)).map_surjective
    ((F.commShiftIso (1 : ℤ)).inv.app (single p.V.sp) ≫ a ≫ i.hom)
  refine ⟨_,y,fun q h eqy => ha q h ?_⟩
  change F.map ((singleMap h.V.sp)⟦(1 : ℤ)⟧') ≫ a = 0
  rw (transparency := .instances) [← cancel_mono i.hom, zero_comp, Category.assoc,
    ← cancel_epi ((F.commShiftIso (1 : ℤ)).inv.app (single q.V.sp)), comp_zero,
    ← F.commShiftIso_inv_naturality_assoc, ← hy, ← Functor.map_comp, eqy, Functor.map_zero]

lemma good_theory (e : ExactCell F) (rel : ∀ A, AffEt A → IsZero (F.obj A))
    (van : ∀ (n : ℤ) (A : Aff k) (x : F.obj (single A.sp) ⟶ Z⟦n⟧) (p : PrimeSpectrum A.R),
      ∃ (B : Aff k) (f : A ⟶ B) (q : PrimeSpectrum B.R),
        f.hom.Etale ∧ F.map (singleMap f.sp) ≫ x = 0 ∧ q.comap f.hom = p) :
    Good (theory F Z) := by
  have iso {A B} (g : A ⟶ B) (h : AffEt (cone g)) : IsIso (F.map g) :=
    (Triangle.isZero₃_iff_isIso₁ _ (e g)).mp (rel _ h)
  refine ⟨?_,?_,fun _ _ => comp_zero,
    fun A _ _ => (rel _ (.empty A)).eq_of_src ..,?_,
    fun p x => mv F e (fun q => iso _ (.nis q)) p x, fun {n} => van n⟩
  · simp [theory]
  · simp [theory]
  · intro n p x h
    have : Epi (F.map (singleMap p.f.sp)) :=
      epi_gal _ _ _ _ (iso _ (.gal p))
    exact (cancel_epi (F.map (singleMap p.f.sp))).mp (h.trans comp_zero.symm)

end OAI.NumberTheory.Transcendence.DA
