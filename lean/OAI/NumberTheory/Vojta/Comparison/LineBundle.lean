module

public import OAI.NumberTheory.Vojta.Statements
public import OAI.NumberTheory.Vojta.Geometry.Comparison.LineBundles
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BoundaryLine
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
import OAI.NumberTheory.Vojta.Geometry.Comparison.TensorProduct
import OAI.NumberTheory.Transcendence.Geo.Ideal.FG

/-! # Passage to the Mathlib-only formulation: representation of lines -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (lineMeaning)
open Geometry.Bridge (sheaf trivialization eval)

variable {X Y : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

/-- Basic relation: L represents M. -/
def Represents (L : X.Line) (M : X.Modules) : Prop :=
  Nonempty (M ≅ sheaf L)

lemma isLine_iff_exists_representation : IsLine M ↔ ∃ L, Represents L M :=
  (lineMeaning.cover M).symm.trans
    (exists_congr fun _ => ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩)

lemma represents_sheaf (L : X.Line) : Represents L (sheaf L) := ⟨Iso.refl _⟩

lemma Represents.line (h : Represents L M) : IsLine M := isLine_iff_exists_representation.mpr ⟨L, h⟩

lemma Represents.trans (h : Represents L M) (e : M ≅ N) : Represents L N :=
  let ⟨i⟩ := h; ⟨e.symm ≪≫ i⟩

lemma Represents.congr (h : Represents L M) (e : L.Isomorphic L') : Represents L' M := by
  obtain ⟨i⟩ := (lineMeaning.iso _ _).mp e
  obtain ⟨j⟩ := h
  exact ⟨j ≪≫ i⟩

lemma Represents.isomorphic (h : Represents L M) (h' : Represents L' M) : L.Isomorphic L' := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := h'
  exact (lineMeaning.iso _ _).mpr ⟨i.symm ≪≫ j⟩

lemma Represents.pull (h : Represents L M) (f : Y ⟶ X) : Represents (f.lineMap L) (pb f M) := by
  obtain ⟨i⟩ := h
  obtain ⟨j, _⟩ := lineMeaning.pullback f L
  exact ⟨(Scheme.Modules.pullback f).mapIso i ≪≫ j⟩

open MonoidalCategory in
lemma Represents.mul (h : Represents L M) (h' : Represents L' N) :
    Represents (L * L') (tensor M N) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := h'
  obtain ⟨k⟩ := lineMeaning.tensor L L'
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let i' : presheaf M ≅ presheaf (sheaf L) :=
    (Scheme.Modules.toPresheafOfModules X).mapIso i
  let j' : presheaf N ≅ presheaf (sheaf L') :=
    (Scheme.Modules.toPresheafOfModules X).mapIso j
  exact ⟨F.mapIso (i' ⊗ᵢ j') ≪≫ k.symm⟩

lemma Represents.pow (h : Represents L M) (n : ℕ) : Represents (L ^ n) (tensorPow M n) := by
  unfold tensorPow
  induction n with
  | zero =>
    obtain ⟨i⟩ := lineMeaning.one X
    rw [pow_zero]
    exact ⟨i.symm⟩
  | succ n ih =>
    erw [pow_succ, Function.iterate_succ_apply']
    exact ih.mul h

/-! ### Stalk coordinates -/

section
open TopCat.Presheaf

lemma germ_smul (N : X.Modules) (U : X.Opens) (x : X) (hx : x ∈ U)
    (r : Γ(X, U)) (s : Γ(N, U)) :
    N.presheaf.germ U x hx (r • s) =
      X.presheaf.germ U x hx r • N.presheaf.germ U x hx s :=
  (presheaf N).germ_smul _ _ _ _ _

def stalkAdd (e : M ≅ N) (x : X) : OAI.NumberTheory.Vojta.stalk M x ≃+ OAI.NumberTheory.Vojta.stalk N x :=
  ((Scheme.Modules.toPresheaf X ⋙ stalkFunctor _ x).mapIso e).addCommGroupIsoToAddEquiv

theorem stalkAdd_germ (e : M ≅ N) {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(M, U)) :
    stalkAdd e x (M.presheaf.germ U x hx s) =
      N.presheaf.germ U x hx (e.hom.app U s) :=
  stalkFunctor_map_germ_apply _ _ _ e.hom.mapPresheaf _

def stalkEquiv (e : M ≅ N) (x : X) :
    OAI.NumberTheory.Vojta.stalk M x ≃ₗ[O x] OAI.NumberTheory.Vojta.stalk N x where
  __ := stalkAdd e x
  map_smul' a v := by
    change stalkAdd e x (a • v) = a • stalkAdd e x v
    obtain ⟨U, hx, r, rfl⟩ := X.presheaf.exists_germ_eq a
    obtain ⟨V, h, hx', s, rfl⟩ := M.presheaf.exists_le_germ_eq v hx
    rw [← germ_res_apply _ (homOfLE h) x hx' r, ← germ_smul, stalkAdd_germ,
      Scheme.Modules.Hom.app_smul, germ_smul, stalkAdd_germ]

theorem stalkEquiv_germ (e : M ≅ N) {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(M, U)) :
    stalkEquiv e x (OAI.NumberTheory.Vojta.germ M s x hx) = OAI.NumberTheory.Vojta.germ N (e.hom.app U s) x hx :=
  stalkAdd_germ e x hx s

end

/-- Coordinates induced by an isomorphism ("presentation"). -/
def coord (e : M ≅ sheaf L) : StalkCoordinates M :=
  fun x => (stalkEquiv e x).trans (show stalk (sheaf L) x ≃ₗ[O x] O x from trivialization L x)

open scoped Classical

def rawCoord (b : StalkCoordinates M) {U : X.Opens} (s : Γ(M, U)) : X.Raw :=
  fun x => if hx : x ∈ U then b x (germ M s x hx) else (0 : O x)

abbrev raw (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) : X.Raw :=
  rawCoord (coord e) s

lemma generates_iff (b : StalkCoordinates M) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    Generates M s x hx ↔ IsUnit (b x (germ M s x hx)) := by
  rw [Generates, ← Submodule.map_eq_top_iff (e := b x), Submodule.map_span, Set.image_singleton]
  exact Ideal.span_singleton_eq_top

/-- Coordinate in the presentation, via its map on sections. -/
theorem coord_eq (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    coord e x (germ M s x hx) = eval L (e.hom.app U s) x hx := by
  unfold coord
  rw [LinearEquiv.trans_apply, stalkEquiv_germ]
  rfl

theorem raw_coord (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    coord e x (germ M s x hx) = raw e s x :=
  by unfold raw rawCoord; erw [dite_eq_left hx]

theorem raw_eval (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    raw e s x = eval L (e.hom.app U s) x hx :=
  (raw_coord ..).symm.trans (coord_eq ..)

theorem raw_regOn (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) :
    L.RegOn U (raw e s) :=
  (lineMeaning.section_iff ..).mpr ⟨_, fun x hx => (raw_eval e s x hx).symm⟩

theorem lift_section (e : M ≅ sheaf L) {U : X.Opens} {r : X.Raw} (hr : L.RegOn U r) :
    ∃ s : Γ(M, U), ∀ x ∈ U, raw e s x = r x := by
  obtain ⟨t, h⟩ := (lineMeaning.section_iff ..).mp hr
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2 t
  exact ⟨s, fun x hx => (raw_eval ..).trans (h x hx)⟩

theorem lift_global (e : M ≅ sheaf L) {r : X.Raw} (hr : L.Reg r) :
    ∃ s : Γ(M, ⊤), raw e s = r := by
  obtain ⟨s, h⟩ := lift_section (U := ⊤) e (hr.regOn _)
  exact ⟨s, funext fun x => h x trivial⟩

theorem raw_reg (e : M ≅ sheaf L) (s : Γ(M, ⊤)) : L.Reg (raw e s) :=
  fun _ => raw_regOn e s trivial

theorem raw_generates (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    Generates M s x hx ↔ IsUnit (raw e s x) := by
  rw [generates_iff (coord e), raw_coord]
  rfl

theorem raw_ne_zero (e : M ≅ sheaf L) (s : Γ(M, ⊤)) :
    raw e s ≠ 0 ↔ s ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    refine TopCat.Presheaf.section_ext ⟨M.presheaf, Scheme.Modules.isSheaf _⟩ _ s 0 fun x hx => ?_
    change germ M s x hx = M.presheaf.germ _ x hx 0
    rw [map_zero, ← (coord e x).injective.eq_iff, map_zero, raw_coord, h]
    rfl
  · rintro rfl
    ext x
    change raw e 0 x = (0 : O x)
    rw [← raw_coord e (U := ⊤) 0 x trivial]
    simp only [germ, map_zero]
    rfl

lemma change_basis {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
    (e f : A ≃ₗ[R] R) :
    ∃ u : R, IsUnit u ∧ ∀ a, f a = u * e a := by
  let g := e.symm.trans f
  have h (r : R) : g r = g 1 * r :=
    (by simpa using g.map_smul r 1 : g r = r * g 1).trans (mul_comm ..)
  refine ⟨g 1, isUnit_iff_exists_inv.mpr ⟨g.symm 1, ?_⟩, fun a => ?_⟩
  · rw [← h, g.apply_symm_apply]
  · rw [← h]
    simp [g]

lemma eval_mul (t : sheaf L ≅ sheaf L') (u : X.Rawˣ)
    (h : Geometry.Bridge.MulBy t u)
    {U : X.Opens} (s : Γ(sheaf L, U)) (x : X) (hx : x ∈ U) :
    eval L' (t.hom.app U s) x hx = u.val x * eval L s x hx := by
  change trivialization L' x (germ (sheaf L') _ _ _) = _
  rw [← stalkEquiv_germ]
  exact h ..

/-! ### Line of a divisor -/

lemma effectiveCartier_iff (D : X.IdealSheafData) : IsEffectiveCartier D ↔ D.IsCartier :=
  Scheme.IdealSheafData.isCartier_iff.symm

lemma lineOf_iff {D : X.IdealSheafData} (h : IsEffectiveCartier D) :
    LineOf D M ↔ Represents (Geometry.cartierLine D) M := by
  have hc := (effectiveCartier_iff D).mp h
  have cut := Geometry.cuts_cartier hc
  constructor
  · rintro ⟨hm, s, hs⟩
    obtain ⟨L, hL⟩ := isLine_iff_exists_representation.mp hm
    obtain ⟨e⟩ := hL
    have hL : Represents L M := ⟨e⟩
    refine hL.congr (cut.isomorphic ⟨raw_reg e s, fun x => ?_⟩ hc).symm
    obtain ⟨f, eq, _⟩ := hs x
    obtain ⟨u, hu, h⟩ := change_basis (coord e x) f
    erw [h, Ideal.span_singleton_mul_left_unit hu, raw_coord] at eq
    exact eq
  · intro h
    refine ⟨h.line, ?_⟩
    obtain ⟨e⟩ := h
    obtain ⟨s, hs⟩ := lift_global e cut.reg
    refine ⟨s, fun x => ⟨coord e x, ?_⟩⟩
    dsimp only
    erw [raw_coord, hs]
    exact ⟨cut.stalk x, (hc.principal x).of_le_span (cut.stalk x).le⟩

theorem lineFacts (X : Scheme.{0}) : LineFacts X where
  coords _ h := by
    obtain ⟨_, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    exact ⟨coord e⟩
  frame M h x := by
    obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    obtain ⟨u, hu⟩ := L.exists_frame' x
    obtain ⟨U, hx, hu⟩ := (lineMeaning.at_iff ..).mp hu
    obtain ⟨s, hs⟩ := lift_section e hu
    refine ⟨U, hx, s, fun y hy => ?_⟩
    rw [raw_generates e, hs y hy]
    exact Pi.isUnit_iff.mp u.isUnit y
  iso _ _ e h := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    exact (h.trans e).line
  pull f _ h := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    exact (h.pull f).line
  tensor_line _ _ h h' := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    obtain ⟨_, h'⟩ := isLine_iff_exists_representation.mp h'
    exact (h.mul h').line
  powers _ h n := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    exact (h.pow n).line
  divisor D h := ⟨_, fun _ => (lineOf_iff h).trans
    ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩⟩
  ideal I := ⟨fun _ => I.mem_support_iff_stalk_ne_top.not.trans not_not,
    fun y => (I.ker_mapOs_subschemeι y).symm⟩

end OAI.NumberTheory.Vojta.Comparison
