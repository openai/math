module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Arrangement
public import OAI.NumberTheory.Transcendence.MixedTate.DA.GeomPoints
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Facts
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Monoidal
import OAI.NumberTheory.Transcendence.MixedTate.DA.Excision

/-!
# Working with closed supports

A `Zone` on X is the complement of some open immersion into X. We
work with relative motives supported there. Over ℚ, we can test
support conditions using complex points, which we do throughout.

Includes:
* `DoubleCover`: criterion for transfer across a ramified double cover
* A line calculation in DA: see second half of file
* Standard supports on products with affine lines; action of squaring
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DAgm.Relative

open SmFT

/-- A support zone. -/
structure Zone (X : SmFT ℚ) where
  U : SmFT ℚ
  i : U ⟶ X
  imm : Imm i

variable {X Y Z B : SmFT ℚ}

def Zone.holds (P : Zone X) (x : X.cp) : Prop := x ∉ Set.range P.i.cp

abbrev Zone.R (P : Zone X) := rel P.i

lemma Zone.not_holds (P : Zone X) (x : X.cp) :
    ¬ P.holds x ↔ x ∈ Set.range P.i.cp := not_not

lemma Zone.out (P : Zone X) (u : P.U.cp) : ¬ P.holds (P.i.cp u) :=
  (P.not_holds _).mpr ⟨_, rfl⟩

lemma exists_zone {p : X.cp → Prop} (h : ZOpen (fun x => ¬ p x)) :
    ∃ P : Zone X, ∀ x, P.holds x ↔ p x := by
  obtain ⟨U, j, hj, e⟩ := h.chart
  exact ⟨⟨U, j, hj⟩, fun x => (not_congr (e x)).trans not_not⟩

def Fits (P : Zone X) (D : Zone Y) (f : X ⟶ Y) : Prop :=
  ∀ x, P.holds x ↔ D.holds (f.cp x)

lemma Zone.pre (D : Zone Y) (f : X ⟶ Y) : ∃ P : Zone X, Fits P D f :=
  exists_zone ((D.imm.zOpen.pre f).cong (fun _ => (D.not_holds _).symm))

namespace Fits

variable {P : Zone X} {D : Zone Y} {E : Zone Z} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma refl (P : Zone X) : Fits P P (𝟙 X) := fun x => by rw [cp_id]

lemma trans (h : Fits P D f) (k : Fits D E g) : Fits P E (f ≫ g) :=
  fun x => by rw [h x, k, cp_comp]

variable (h : Fits P D f)

section
include h

lemma outside (x : X.cp) :
    x ∈ Set.range P.i.cp ↔ f.cp x ∈ Set.range D.i.cp :=
  not_iff_not.mp (h x)

lemma small_exists : ∃ a, a ≫ D.i = P.i ≫ f := by
  apply D.imm.factor
  intro x
  rw [cp_comp, ← h.outside]
  exact ⟨_, rfl⟩

def small : P.U ⟶ D.U := h.small_exists.choose

@[reassoc] lemma fac : h.small ≫ D.i = P.i ≫ f :=
  h.small_exists.choose_spec

lemma pb : CPB h.small P.i D.i f := P.imm.cpb D.imm h.fac h.outside

lemma small_cp (x : P.U.cp) :
    D.i.cp (h.small.cp x) = f.cp (P.i.cp x) := comm_cp h.fac x

def map : P.R ⟶ D.R := relMap _ _ _ _ h.fac

lemma rel_eq {a : P.U ⟶ D.U} (w : a ≫ D.i = P.i ≫ f) :
    relMap _ _ _ _ w = h.map := by
  have := D.imm.mono
  have : a = h.small := (cancel_mono _).mp (w.trans h.fac.symm)
  subst a
  rfl

lemma map_comp (k : Fits D E g) : h.map ≫ k.map = (h.trans k).map := by
  rw [map, map, relMap_comp, (h.trans k).rel_eq]

lemma iso_ét (hf : Ét f) (uniq : ∀ y, D.holds y → ∃! x, f.cp x = y) :
    IsIso h.map := by
  have := D.imm
  exact isIso_relMap_nis _ _ _ _ _ (nis_of_cp _ _ uniq) h.pb

lemma iso_imm (hf : Imm f) (cov : ∀ y, D.holds y → y ∈ Set.range f.cp) :
    IsIso h.map := by
  refine h.iso_ét hf.ét (fun y hy => ?_)
  obtain ⟨x, rfl⟩ := cov y hy
  exact ⟨x, rfl, fun _ h => hf.inj h⟩

lemma map_congr {f' : X ⟶ Y} (h' : Fits P D f') (w : f = f') :
    h.map = h'.map := by subst f'; rfl

lemma map_comm (k : Fits D E g) {D' : Zone B} {f' : X ⟶ B} {g' : B ⟶ Z}
    (h' : Fits P D' f') (k' : Fits D' E g') (w : f ≫ g = f' ≫ g') :
    h.map ≫ k.map = h'.map ≫ k'.map := by
  rw [map_comp, map_comp]
  exact map_congr _ _ w

end

lemma map_id (k : Fits P P (𝟙 X)) : k.map = 𝟙 _ := by
  rw [← k.rel_eq (a := 𝟙 _) (by simp), relMap_id]

end Fits

/-! ## Double covers -/

structure DoubleCover (f : X ⟶ Y) (t : X ⟶ X) : Prop where
  proper : IsProper f.base.hom
  square : t ≫ t = 𝟙 X
  over : t ≫ f = f
  surj : Function.Surjective f.cp
  fiber (x y) : f.cp x = f.cp y → x = y ∨ x = t.cp y

namespace DoubleCover

variable {f : X ⟶ Y} {t : X ⟶ X} (H : DoubleCover f t)
include H

lemma split_unramified (hf : Ét f) (free : ∀ x, t.cp x ≠ x) : DoubleSplit t f := by
  let σ : Fin 2 → (X ⟶ X) := ![𝟙 X, t]
  have gal : Gal f σ := by
    have := H.proper
    refine gal_of_cp f σ H.surj ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [σ, H.over]
    · intro i
      fin_cases i
      · exact ⟨1, fun j => Category.id_comp _⟩
      refine ⟨Equiv.swap 0 1, fun j => ?_⟩
      fin_cases j <;> simp [σ, H.square]
    intro x y e
    rcases H.fiber _ _ e.symm with rfl|rfl
    · refine ⟨0, cp_id _, fun i => ?_⟩
      fin_cases i <;> simp [σ, free]
    · refine ⟨1, rfl, fun i => ?_⟩
      fin_cases i <;> simp [σ, Ne.symm (free _)]
  obtain ⟨r, h₁, h₂⟩ := gal_section gal
  exact ⟨r, h₁, by simpa [Fin.sum_univ_two, σ, evenProj, motive, mot] using h₂⟩

lemma uniq {x y : X.cp} (fixed : t.cp y = y) (e : f.cp x = f.cp y) : x = y :=
  (H.fiber _ _ e).elim id fun h => h.trans fixed

/-- Choose the branch locus as zone. -/
lemma exists_branch : ∃ D : Zone Y, ∀ x, D.holds (f.cp x) ↔ t.cp x = x := by
  have := X.sepX
  have := H.proper
  let k := Limits.equalizer.ι t.base.hom (𝟙 X.X)
  let p := k ≫ f.base.hom
  have h := p.isClosedMap.isClosed_range
  obtain ⟨D, hD⟩ := exists_zone (p := fun y : Y.cp => y.supp ∈ Set.range p)
    ⟨⟨_, h.isOpen_compl⟩, fun _ => Iff.rfl⟩
  have test (x : X.cp) : t.cp x = x ↔ x.supp ∈ Set.range k := by
    rw [Subtype.ext_iff]
    have h := Scheme.Hom.eq_pt_iff_support_range t.base.hom (𝟙 X.X) x.val
    rw [Scheme.pt.pt_id] at h
    exact h
  refine ⟨D, fun x => ?_⟩
  rw [hD]
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (p.ac_mem_range (f.cp x).val).mpr hx
    obtain ⟨y, hy⟩ := X.exists_cp_val (k.pt z)
    have fix : t.cp y = y := by
      rw [test, cp.supp, hy]
      exact ⟨_, rfl⟩
    have e : f.cp y = f.cp x := by
      apply Subtype.ext
      change f.base.hom.pt y.val = _
      rw [hy, ← Scheme.pt.pt_comp]
      exact hz
    rw [H.uniq fix e.symm, fix]
  · rw [test, supp_cp]
    rintro ⟨z, hz⟩
    rw [← hz]
    exact ⟨z, rfl⟩

variable {P : Zone X} {D : Zone Y}

lemma smallCover (h : Fits P D f) (k : Fits P P t) :
    DoubleCover h.small k.small := by
  have := D.imm.mono
  have := P.imm.mono
  refine ⟨MorphismProperty.of_isPullback (P := @IsProper) h.pb.flip H.proper, ?_, ?_, ?_, ?_⟩
  · rw [← cancel_mono P.i, Category.assoc, k.fac, k.fac_assoc, H.square,
      Category.id_comp, Category.comp_id]
  · rw [← cancel_mono D.i, Category.assoc, h.fac, k.fac_assoc, H.over]
  · intro y
    exact h.pb.mem_range y |>.mpr (H.surj _)
  · intro x y e
    have big : f.cp (P.i.cp x) = f.cp (P.i.cp y) := by
      rw [← h.small_cp, ← h.small_cp, e]
    rcases H.fiber _ _ big with w|w
    · exact .inl (P.imm.inj w)
    · exact .inr (P.imm.inj (w.trans (k.small_cp _).symm))

/-- Transfer reduces to checking an isomorphism on the branch locus. -/
lemma split
    (hf : ∀ x, t.cp x ≠ x → ÉtAt f x)
    (branch : ∀ (P : Zone X) (D : Zone Y), (∀ x, P.holds x ↔ t.cp x = x) →
      ∀ h : Fits P D f, IsIso h.map) :
    DoubleSplit t f := by
  obtain ⟨D, hD⟩ := H.exists_branch
  obtain ⟨P, h⟩ := D.pre f
  have k : Fits P P t := by
    intro x
    rw [h x, h (t.cp x), fac_cp H.over]
  have hP (x) := (h x).trans (hD x)
  have free (x : P.U.cp) : t.cp (P.i.cp x) ≠ P.i.cp x :=
    mt (hP _).mpr (P.out x)
  have sm := H.smallCover h k
  refine Double.split _ _ _ _ _ _ k.fac h.fac (sm.split_unramified ?_ ?_)
    (branch _ _ hP h) sm.over H.over H.square
  · refine Ét.of_trans ?_ D.imm.ét
    rw [h.fac]
    exact etale_of_cp _ (fun x => (P.imm.ét.atCp x).trans (hf _ (free x)))
  · intro x hx
    exact free x (by rw [← k.small_cp, hx])

end DoubleCover

/-! ## Standard line -/

namespace Standard

abbrev L : SmFT ℚ := line ℚ
abbrev T : SmFT ℚ := torus ℚ

def valL : L.cp ≃ ℂ := A1.ptEquiv _
def valT : T.cp ≃ ℂˣ := Gm.ptEquiv _

@[simp] lemma valL_lineOf (a : Γ(X.X, ⊤)) (x : X.cp) :
    valL ((X.lineOf a).cp x) = x.val.evalΓ a := A1.ptEquiv_ofCoord_pt ..

@[simp] lemma valT_torusOf (a : (Γ(X.X, ⊤))ˣ) (x : X.cp) :
    valT ((X.torusOf a).cp x) = x.val.evalUnit a := Gm.ptEquiv_ofCoord_pt ..

def punct : T ⟶ L := torusToLine ℚ

lemma imm_punct : Imm punct := inferInstanceAs (IsOpenImmersion (Gm.toA1 ℚ).hom)

@[simp] lemma valL_punct (x : T.cp) :
    valL (punct.cp x) = valT x := Gm.ptEquiv_toA1_pt _

lemma mem_range_punct (x : L.cp) : x ∈ Set.range punct.cp ↔ valL x ≠ 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro h
    refine ⟨valT.symm (Units.mk0 _ h), valL.injective ?_⟩
    simp

def square : L ⟶ L := L.lineOf ((A1.coord ℚ)^2)

def minus : L ⟶ L := L.lineOf (-A1.coord ℚ)

@[simp] lemma valL_square (x : L.cp) :
    valL (square.cp x) = valL x ^ 2 := by
  rw [square, valL_lineOf, map_pow]; rfl

@[simp] lemma valL_minus (x : L.cp) :
    valL (minus.cp x) = -valL x := by
  rw [minus, valL_lineOf, map_neg]; rfl

lemma minus_square : minus ≫ square = square := by
  refine cp_ext fun x => valL.injective ?_
  simp [cp_comp]

def squareT : T ⟶ T := pair (𝟙 T) (𝟙 T) ≫ torusMul ℚ

@[simp] lemma valT_square (x : T.cp) :
    valT (squareT.cp x) = valT x ^ 2 := by
  change Gm.ptEquiv _ (squareT.base.pt x) = _
  rw [Gm.ptEquiv_pt, squareT, pair_torusMul_coord, map_mul, pow_two]
  simp
  rfl

lemma squareT_punct : squareT ≫ punct = punct ≫ square := by
  refine cp_ext fun x => valL.injective ?_
  simp [cp_comp]

abbrev Total (X : SmFT ℚ) := X.prod L

def zone (X : SmFT ℚ) : Zone (Total X) where
  U := X.prod T
  i := prodMap (𝟙 X) punct
  imm := (cpb_prod_right ..).imm imm_punct

def value (x : (Total X).cp) : ℂ := valL ((snd ..).cp x)

lemma holds_iff (x : (Total X).cp) : (zone X).holds x ↔ value x = 0 := by
  change x ∉ Set.range (prodMap (𝟙 X) punct).cp ↔ _
  rw [(cpb_prod_right ..).mem_range, mem_range_punct, not_not]
  rfl

abbrev proj (X : SmFT ℚ) := fst X L

lemma cp_total_ext {x y : (Total X).cp} (h₁ : (proj X).cp x = (proj X).cp y)
    (h₂ : value x = value y) : x = y := prod_cp_ext h₁ (valL.injective h₂)

@[simp] lemma value_pair (a : Z ⟶ X) (t : Z ⟶ L) (z : Z.cp) :
    value ((pair a t).cp z) = valL (t.cp z) := by simp [value]

def zeroSec (X : SmFT ℚ) : X ⟶ Total X := pair (𝟙 X) (X.lineOf 0)

@[reassoc] lemma zero_proj (X : SmFT ℚ) : zeroSec X ≫ proj X = 𝟙 X := pair_fst ..

@[simp] lemma proj_cp_zero (x : X.cp) : (proj X).cp ((zeroSec X).cp x) = x := by
  rw [fac_cp (zero_proj _), cp_id]

@[simp] lemma value_zero (x : X.cp) : value ((zeroSec X).cp x) = 0 := by
  rw [zeroSec, value_pair, valL_lineOf, map_zero]

def fiberMap (X : SmFT ℚ) (l : L ⟶ L) : Total X ⟶ Total X := prodMap (𝟙 X) l

@[simp] lemma value_fiber_square (x : (Total X).cp) :
    value ((fiberMap X square).cp x) = value x ^ 2 := by simp [fiberMap, value]

@[simp] lemma value_fiber_minus (x : (Total X).cp) :
    value ((fiberMap X minus).cp x) = -value x := by simp [fiberMap, value]

lemma fiber_proj (X : SmFT ℚ) (l) : fiberMap X l ≫ proj X = proj X := by
  simp [fiberMap, proj]

lemma fit_square (X : SmFT ℚ) : Fits (zone X) (zone X) (fiberMap X square) := by
  intro x
  simp [holds_iff]

lemma fit_minus (X : SmFT ℚ) : Fits (zone X) (zone X) (fiberMap X minus) := by
  intro x
  simp [holds_iff]

lemma iso_fiber (X : SmFT ℚ) (l) : IsIso (mot (fiberMap X l)) := by
  have : IsIso (mot (proj X)) := isIso_Q_map (W_line X)
  have e : mot (fiberMap X l) = 𝟙 _ := by
    rw [← cancel_mono (mot (proj X)), ← mot_comp, fiber_proj, Category.id_comp]
  rw [e]; infer_instance

open Preadditive MixedTate.DAK

lemma iso_double_sub (A : DAgm ℚ) (u : A ⟶ A) (hu : u ≫ u = u) :
    IsIso (𝟙 A + 𝟙 A - u) := by
  refine ⟨(2:ℚ)⁻¹ • (𝟙 A + u), ?_, ?_⟩
  · rw [Linear.comp_smul, comp_add, Category.comp_id, sub_comp, hu,
      add_comp, Category.id_comp, add_sub_cancel_right, sub_add_cancel, half_double]
  · rw [Linear.smul_comp, add_comp, Category.id_comp, comp_sub, hu,
      comp_add, Category.comp_id, add_sub_cancel_right, sub_add_cancel, half_double]

open MonoidalCategory in
lemma iso_prod_right (X : SmFT ℚ) (g : Y ⟶ Z) (hg : IsIso (mot g)) :
    IsIso (mot (prodMap (𝟙 X) g)) := by
  let F := Cell.singleFunctor (SmFT ℚ) ⋙ Q ℚ
  have : IsIso (F.map g) := hg
  change IsIso (F.map (X ◁ g))
  rw [Functor.Monoidal.map_whiskerLeft]
  infer_instance

variable [FieldFacts]

lemma iso_squareT : IsIso (mot squareT) := by
  have mul : mot (torusMul ℚ) = mot (fst ..) + mot (snd ..) -
      mot ((T.prod T).toBase ≫ torusPt 1) := FieldFacts.torusMul ℚ
  rw [squareT, mot_comp, mul, comp_sub, comp_add, ← mot_comp, ← mot_comp,
    ← mot_comp, pair_fst, pair_snd, mot_id, comp_toBase_assoc]
  exact iso_double_sub _ _ (by rw [← mot_comp, comp_toBase_assoc])

lemma iso_square (X : SmFT ℚ) : IsIso (fit_square X).map := by
  have h : prodMap (𝟙 X) squareT ≫ (zone X).i = (zone X).i ≫ fiberMap X square := by
    change _ ≫ prodMap _ _ = prodMap _ _ ≫ prodMap _ _
    rw [← prodMap_comp, ← prodMap_comp, squareT_punct]
  rw [← (fit_square X).rel_eq h]
  exact isIso_relMap_of_isIso _ _ _ _ _ (iso_prod_right _ _ iso_squareT) (iso_fiber ..)

lemma id_minus (X : SmFT ℚ) : (fit_minus X).map = 𝟙 _ := by
  have := iso_square X
  rw [← cancel_mono (fit_square X).map, Category.id_comp, Fits.map_comp]
  apply Fits.map_congr
  simp [fiberMap, ← prodMap_comp, minus_square]

end Standard

end OAI.NumberTheory.Transcendence.DAgm.Relative

/-!
# A line calculation in DA

Here is a simple special case of purity and compatibility with
(completely ramified) pullback. Our setting is smooth varieties
over ℚ, and we formulate assumptions in terms of complex points
when convenient.

Consider a smooth closed part Z of X. Suppose we have a line
coordinate v, vanishing on Z, such that the map (b, v) to a trivial
line over B is étale near Z. Also suppose Z is étale over B. We
identify the relative motive with supports Z with that for the
standard pair Gm → A¹ times Z. This is done via an étale tube
in X ×_B Z. The calculation is natural for maps over B restricting
to the identity on Z and respecting line coordinates (up to any
endomorphism of A¹ preserving the standard pair).

We require b defined everywhere. We take v everywhere defined on
complex points (even compatibility conditions hold everywhere);
however, v need be regular only near Z — e.g., one may define v
to be zero outside a suitable open neighborhood.

Two applications:
* Negation fixing Z gives the identity on the relative motive.
* A double cover ramified at Z, compatible with squaring in the
  coordinate direction, enjoys the transfer property.

In these applications we needn't even assume smoothness and
étaleness of Z. We construct the center Z as a fixed locus,
open in v = 0 by étaleness of (b, v).
-/

namespace OAI.NumberTheory.Transcendence.DAgm.Relative

open SmFT Standard

variable {X Y Z B : SmFT ℚ}

/-! ## Coordinates -/

/-- An étale coordinate over B around S.
Expressed by existence of a chart realizing the values. -/
structure Coord (S : X.cp → Prop) (b : X ⟶ B) (v : X.cp → ℂ) : Prop where
  zero : ∀ x, S x → v x = 0
  chart : ∃ (U : SmFT ℚ) (j : U ⟶ X) (t : U ⟶ Total B),
    Imm j ∧ (∀ x, S x → x ∈ Set.range j.cp) ∧
    t ≫ proj B = j ≫ b ∧ (∀ u, value (t.cp u) = v (j.cp u)) ∧ Ét t

variable {S : X.cp → Prop} {b : X ⟶ B} {v : X.cp → ℂ}

lemma Coord.of_local
    (zero : ∀ x, S x → v x = 0)
    {U : SmFT ℚ} {j : U ⟶ X} {t : U ⟶ Total B}
    (hj : Imm j) (cov : ∀ x, S x → x ∈ Set.range j.cp)
    (hb : t ≫ proj B = j ≫ b)
    (val : ∀ u, value (t.cp u) = v (j.cp u))
    (ht : ∀ u, S (j.cp u) → ÉtAt t u) :
    Coord S b v := by
  obtain ⟨W, i, hi, e⟩ := (ZOpen.étAt t).chart
  refine ⟨zero, W, i ≫ j, i ≫ t, hi.trans hj, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, rfl⟩ := cov x hx
    obtain ⟨w, rfl⟩ := (e _).mpr (ht u hx)
    exact ⟨w, cp_comp ..⟩
  · simp [hb]
  · simp [cp_comp, val]
  · exact etale_of_cp _ fun w => (hi.ét.atCp w).trans ((e _).mp ⟨w, rfl⟩)

lemma Coord.mono (h : Coord S b v) {S' : X.cp → Prop} (h' : ∀ x, S' x → S x) :
    Coord S' b v := by
  obtain ⟨U, j, t, hj, cov, r⟩ := h.chart
  exact ⟨fun x hx => h.zero x (h' x hx), U, j, t, hj, fun x hx => cov x (h' x hx), r⟩

lemma Coord.pre (h : Coord S b v) {f : Y ⟶ X} (hf : Ét f)
    {S' : Y.cp → Prop} (h' : ∀ x, S' x → S (f.cp x)) :
    Coord S' (f ≫ b) (v ∘ f.cp) := by
  obtain ⟨U, j, t, hj, cov, hb, val, ht⟩ := h.chart
  obtain ⟨W, j', g, pb⟩ := hj.ét.square f
  refine ⟨fun x hx => h.zero _ (h' x hx), W, j', g ≫ t, pb.imm hj,
    (fun x hx => (pb.mem_range x).mpr (cov _ (h' x hx))),
    ?_, ?_, (pb.sym.ét hf).trans ht⟩
  · rw [Category.assoc, hb, ← Category.assoc, ← pb.eqn, Category.assoc]
  · intro x
    rw [cp_comp, val, Function.comp_apply, pb.eq_cp]

/-! ## Realizing the center -/

structure Center (S : X.cp → Prop) (b : X ⟶ B) (z : Z ⟶ X) : Prop where
  ét : Ét (z ≫ b)
  inj : Function.Injective z.cp
  mem (x) : x ∈ Set.range z.cp ↔ S x

lemma Center.on {z : Z ⟶ X} (h : Center S b z) (x) : S (z.cp x) := (h.mem _).mp ⟨x, rfl⟩

lemma Coord.fixed_center (h : Coord S b v)
    (r : X ⟶ X) (fix : ∀ x, S x ↔ r.cp x = x)
    (base : r ≫ b = b) (neg : ∀ x, v (r.cp x) = -v x) :
    ∃ (Z : SmFT ℚ) (z : Z ⟶ X), Center S b z := by
  obtain ⟨U, j, t, hj, cov, hb, val, ht⟩ := h.chart
  obtain ⟨A, g, k, q⟩ := ht.square (zeroSec B)
  let a := k ≫ j
  have ea : a ≫ b = g := by
    rw [show a = _ from rfl, Category.assoc, ← hb, ← Category.assoc, ← q.eqn,
      Category.assoc, zero_proj, Category.comp_id]
  have inj : Function.Injective a.cp := by
    intro x y e
    refine q.jointly ?_ (hj.inj ?_)
    · rw [← ea, cp_comp a, cp_comp a, e]
    · exact (cp_comp ..).symm.trans (e.trans (cp_comp ..))
  obtain ⟨W, i, s, p⟩ := hj.ét.square (a ≫ r)
  have eq (x) : r.cp ((i ≫ a).cp x) = j.cp (s.cp x) := by
    rw [cp_comp, ← cp_comp, p.eq_cp]
  have eq' (x) : j.cp ((i ≫ k).cp x) = (i ≫ a).cp x := by
    simp [a, cp_comp]
  have e (x) : t.cp (s.cp x) = t.cp ((i ≫ k).cp x) := by
    refine cp_total_ext ?_ ?_
    · rw [comm_cp hb, comm_cp hb, ← eq, eq', fac_cp base]
    · rw [val, ← eq, neg, ← eq', ← val, cp_comp, ← q.eq_cp, value_zero, neg_zero]
  have op : ZOpen (fun x => S ((i ≫ a).cp x)) := by
    refine (ht.zOpen s (i ≫ k)).cong fun x => ?_
    rw [imp_iff_right (e x), fix, eq, ← eq', hj.inj.eq_iff]
  obtain ⟨Z, d, hd, md⟩ := op.chart
  refine ⟨Z, d ≫ i ≫ a, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ea]
    exact hd.ét.trans ((p.imm hj).ét.trans (q.ét ht))
  · intro x y hxy
    simp only [cp_comp] at hxy
    exact hd.inj ((p.imm hj).inj (inj hxy))
  · intro x
    constructor
    · rintro ⟨z, rfl⟩
      rw [cp_comp]
      exact (md _).mp ⟨z, rfl⟩
    intro hx
    have hr : x ∈ Set.range a.cp := by
      obtain ⟨u, rfl⟩ := cov x hx
      have hm : u ∈ Set.range k.cp := by
        rw [q.sym.mem_range]
        refine ⟨(proj B).cp (t.cp u), cp_total_ext (proj_cp_zero _) ?_⟩
        rw [value_zero, val, h.zero _ hx]
      obtain ⟨w, rfl⟩ := hm
      exact ⟨w, cp_comp ..⟩
    obtain ⟨x, rfl⟩ := hr
    obtain ⟨y, rfl⟩ := (p.mem_range x).mpr (by rw [cp_comp, (fix _).mp hx]; exact cov _ hx)
    rw [← cp_comp] at hx ⊢
    obtain ⟨z, rfl⟩ := (md y).mpr hx
    exact ⟨z, cp_comp ..⟩

/-! ## Tubes -/

/-- A common Nisnevich neighborhood. -/
structure Tube (P : Zone X) (b : X ⟶ B) (v : X.cp → ℂ) (z : Z ⟶ X) where
  coord : Coord P.holds b v
  center : Center P.holds b z
  W : SmFT ℚ
  x : W ⟶ X
  t : W ⟶ Total Z
  a : W ⟶ Z
  base : x ≫ b = a ≫ z ≫ b
  proj_t : t ≫ proj Z = a
  val (w) : value (t.cp w) = v (x.cp w)
  étx : Ét x
  étt : Ét t
  jointly {w w'} : x.cp w = x.cp w' → a.cp w = a.cp w' → w = w'
  diagonal {w} : v (x.cp w) = 0 → x.cp w = z.cp (a.cp w)
  through (y) : ∃ w, x.cp w = z.cp y ∧ a.cp w = y

variable {P : Zone X} {z : Z ⟶ X}

lemma Coord.tube (h : Coord P.holds b v) (c : Center P.holds b z) :
    Nonempty (Tube P b v z) := by
  obtain ⟨U, j, t, hj, cov, hb, val, ht⟩ := h.chart
  obtain ⟨k, hk⟩ := hj.factor z (fun y => cov _ (c.on y))
  obtain ⟨R, u, a, pb⟩ := c.ét.square (j ≫ b)
  obtain ⟨g, hg, pg⟩ := (cpb_prod_left (z ≫ b) Standard.L).factor (u ≫ t) a (by
    rw [Category.assoc, show t ≫ fst .. = _ from hb, pb.eqn])
  have eu := pb.ét c.ét
  have eg : Ét g := by
    apply Ét.of_trans _ ((cpb_prod_left _ _).ét c.ét)
    rw [hg]
    exact eu.trans ht
  -- Remove off-diagonal part of zero locus.
  obtain ⟨W, i, hi, mem⟩ := (ht.zOpen u (a ≫ k)).chart
  refine ⟨h, c, W, i ≫ u ≫ j, i ≫ g, i ≫ a, ?_, ?_, ?_,
    hi.ét.trans (eu.trans hj.ét), hi.ét.trans eg, ?_, ?_, ?_⟩
  · simp [pb.eqn]
  · exact (Category.assoc ..).trans (by rw [pg])
  · intro w
    have e : (snd ..).cp (g.cp (i.cp w)) = (snd ..).cp (t.cp (u.cp (i.cp w))) := by
      rw [← comm_cp hg]
      simp
    rw [cp_comp, value, e, ← value, val, cp_comp, cp_comp]
  · simp only [cp_comp]
    exact fun hx ha => hi.inj (pb.jointly (hj.inj hx) ha)
  · simp only [cp_comp]
    intro w hw
    have e : u.cp (i.cp w) = (a ≫ k).cp (i.cp w) := by
      refine (mem _).mp ⟨w, rfl⟩ (cp_total_ext ?_ ?_)
      · rw [comm_cp hb, comm_cp hb, cp_comp, fac_cp hk,
          ← cp_comp j b, pb.eq_cp, cp_comp]
      · rw [val, val, hw, cp_comp, fac_cp hk, h.zero _ (c.on _)]
    rw [e, cp_comp, fac_cp hk]
  · intro y
    obtain ⟨r, hu, ha⟩ := pb.exists_cp (show (j ≫ b).cp (k.cp y) = (z ≫ b).cp y by
      rw [cp_comp, fac_cp hk, cp_comp])
    obtain ⟨w, rfl⟩ := (mem r).mpr (fun _ => by rw [hu, cp_comp, ha])
    exact ⟨w, by rw [cp_comp, cp_comp, hu, fac_cp hk], by rw [cp_comp, ha]⟩

namespace Tube

variable (T : Tube P b v z)

lemma diag {w} (h : P.holds (T.x.cp w)) : T.x.cp w = z.cp (T.a.cp w) :=
  T.diagonal (T.coord.zero _ h)

lemma uniq_x (x) (h : P.holds x) : ∃! w, T.x.cp w = x := by
  obtain ⟨y, rfl⟩ := (T.center.mem _).mpr h
  obtain ⟨w, hx, ha⟩ := T.through y
  refine ⟨w, hx, fun w' hx' => T.jointly (hx'.trans hx.symm) (T.center.inj ?_)⟩
  rw [ha, ← T.diag (by rw [hx']; exact h), hx']

lemma uniq_t (p) (h : (zone Z).holds p) : ∃! w, T.t.cp w = p := by
  obtain ⟨w, hx, ha⟩ := T.through ((proj Z).cp p)
  rw [holds_iff] at h
  refine ⟨w, cp_total_ext ?_ ?_, fun w' ht => ?_⟩
  · rw [fac_cp T.proj_t, ha]
  · rw [T.val, hx, h, T.coord.zero _ (T.center.on _)]
  have a' : T.a.cp w' = (proj Z).cp p := by rw [← fac_cp T.proj_t, ht]
  refine T.jointly ?_ (a'.trans ha.symm)
  rw [T.diagonal (by rw [← T.val, ht, h]), a', hx]

def D : Zone T.W := (P.pre T.x).choose
lemma left : Fits T.D P T.x := (P.pre T.x).choose_spec
lemma right : Fits T.D (zone Z) T.t := by
  intro w
  rw [T.left w, holds_iff, T.val]
  refine ⟨T.coord.zero _, fun h => ?_⟩
  rw [T.diagonal h]
  exact T.center.on _

lemma iso_left : IsIso T.left.map := T.left.iso_ét T.étx T.uniq_x
lemma iso_right : IsIso T.right.map := T.right.iso_ét T.étt T.uniq_t

/-- Identification of the two support motives. -/
def iso : P.R ≅ (zone Z).R :=
  have := T.iso_left
  have := T.iso_right
  (asIso T.left.map).symm ≪≫ asIso T.right.map

@[reassoc] lemma left_iso : T.left.map ≫ T.iso.hom = T.right.map :=
  have := T.iso_left
  IsIso.hom_inv_id_assoc _ _

/-! ### Naturality -/

variable {P' : Zone Y} {b' : Y ⟶ B} {v' : Y.cp → ℂ} {z' : Z ⟶ Y}
    (T' : Tube P' b' v' z')
    {f : X ⟶ Y} (hf : Fits P P' f)
    (base : f ≫ b' = b) (center : z ≫ f = z')

include hf base center

/-- Refinement of the source tube mapping to the target tube. -/
lemma refine_tube :
    ∃ (W : SmFT ℚ) (i : W ⟶ T.W) (j : W ⟶ T'.W),
      Ét i ∧ (∀ w, T.D.holds w → ∃! p, i.cp p = w) ∧
      i ≫ T.x ≫ f = j ≫ T'.x ∧ i ≫ T.a = j ≫ T'.a := by
  obtain ⟨R, u, v, pb⟩ := T'.étx.square (T.x ≫ f)
  have eq : (u ≫ T.a) ≫ z' ≫ b' = (v ≫ T'.a) ≫ z' ≫ b' := by
    rw [Category.assoc, Category.assoc, ← T'.base, ← Category.assoc v, ← pb.eqn, ← center]
    simp [base, T.base]
  obtain ⟨W, d, hd, mem⟩ := (T'.center.ét.zOpen (u ≫ T.a) (v ≫ T'.a)).chart
  refine ⟨W, d ≫ u, d ≫ v, hd.ét.trans (pb.ét T'.étx), ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨y, hx, ha⟩ := T'.through (T.a.cp w)
    obtain ⟨p, hp, hq⟩ := pb.exists_cp (show (T.x ≫ f).cp w = T'.x.cp y by
      rw [cp_comp, T.diag ((T.left w).mp hw), fac_cp center, hx])
    obtain ⟨p, rfl⟩ := (mem p).mpr fun _ => by rw [cp_comp, cp_comp, hp, hq, ha]
    rw [← cp_comp] at hp
    refine ⟨p, hp, fun p' hp' => ?_⟩
    have hu : u.cp (d.cp p') = u.cp (d.cp p) := by rw [← cp_comp, hp', ← cp_comp, hp]
    refine hd.inj (pb.jointly hu ((T'.uniq_x ((T.x ≫ f).cp w) ?_).unique ?_ ?_))
    · rw [cp_comp, ← hf, ← T.left]; exact hw
    · rw [← pb.eq_cp, ← cp_comp d u, hp']
    · rw [← pb.eq_cp, ← cp_comp d u, hp]
  · rw [Category.assoc, pb.eqn, Category.assoc]
  · rw [Category.assoc, Category.assoc]
    apply cp_ext
    intro p
    rw [cp_comp d, cp_comp d]
    exact (mem _).mp ⟨p, rfl⟩ (comm_cp eq _)

/-- Naturality if on supports f acts identically and transforms
the line coordinate compatibly with l. -/
lemma natural {l : Total Z ⟶ Total Z} (hl : Fits (zone Z) (zone Z) l)
    (proj : l ≫ Standard.proj Z = Standard.proj Z)
    (val : ∀ x p, value p = v x → value (l.cp p) = v' (f.cp x)) :
    hf.map ≫ T'.iso.hom = T.iso.hom ≫ hl.map := by
  obtain ⟨W, i, j, hi, uniq, ex, ea⟩ := T.refine_tube T' hf base center
  have et : (i ≫ T.t) ≫ l = j ≫ T'.t := by
    apply cp_ext
    intro w
    rw [cp_comp, cp_comp, cp_comp j]
    refine cp_total_ext ?_ ?_
    · rw [fac_cp proj, fac_cp T.proj_t, fac_cp T'.proj_t, comm_cp ea]
    · rw [val _ _ (T.val _), T'.val, ← cp_comp T.x, comm_cp ex]
  obtain ⟨C, fi⟩ := T.D.pre i
  have fj : Fits C T'.D j := fun x => by
    rw [fi x, T.left, T'.left, hf, ← cp_comp T.x, comm_cp ex]
  have := fi.iso_ét hi uniq
  have := T.iso_left
  have left := (fi.trans T.left).map_comm hf fj T'.left (by rw [Category.assoc, ex])
  have right := (fi.trans T.right).map_comm hl fj T'.right et
  rw [← fi.map_comp T.left] at left
  rw [← fi.map_comp T.right] at right
  rw [← cancel_epi (fi.map ≫ T.left.map), ← Category.assoc, left, Category.assoc,
    left_iso, ← right, Category.assoc, Category.assoc, left_iso_assoc]

end Tube

/-! ## Applications -/

variable [MixedTate.DAK.FieldFacts]

lemma Coord.negation (h : Coord P.holds b v)
    {r : X ⟶ X} (k : Fits P P r) (fix : ∀ x, P.holds x ↔ r.cp x = x)
    (base : r ≫ b = b) (neg : ∀ x, v (r.cp x) = -v x) :
    k.map = 𝟙 _ := by
  obtain ⟨Z, z, c⟩ := h.fixed_center r fix base neg
  obtain ⟨T⟩ := h.tube c
  have ez : z ≫ r = z := by
    apply cp_ext
    intro y
    rw [cp_comp, (fix _).mp (c.on y)]
  have nat := T.natural T k base ez (fit_minus Z) (fiber_proj ..)
    (fun x p e => by rw [value_fiber_minus, neg, e])
  rw [← cancel_mono T.iso.hom, nat, id_minus, Category.comp_id, Category.id_comp]

lemma DoubleCover.split_square {f : X ⟶ Y} {r : X ⟶ X} (H : DoubleCover f r)
    (ét : ∀ x, r.cp x ≠ x → ÉtAt f x)
    {b' : Y ⟶ B} {v' : Y.cp → ℂ}
    (h : Coord (fun x => r.cp x = x) b v)
    (h' : Coord (fun y => ∃ x, r.cp x = x ∧ f.cp x = y) b' v')
    (neg : ∀ x, v (r.cp x) = -v x)
    (sq : ∀ x, v' (f.cp x) = v x ^ 2)
    (base : f ≫ b' = b) :
    DoubleSplit r f := by
  refine H.split ét fun P D fix k => ?_
  have inv : r ≫ b = b := by rw [← base, ← Category.assoc, H.over]
  have p := h.mono (fun x => (fix x).mp)
  have d : Coord D.holds b' v' := by
    refine h'.mono fun y hy => ?_
    obtain ⟨x, rfl⟩ := H.surj y
    exact ⟨x, (fix x).mp ((k x).mpr hy), rfl⟩
  obtain ⟨Z, z, c⟩ := p.fixed_center r fix inv neg
  have c' : Center D.holds b' (z ≫ f) := by
    constructor
    · rw [Category.assoc, base]
      exact c.ét
    · intro x y e
      rw [cp_comp, cp_comp] at e
      exact c.inj (H.uniq ((fix _).mp (c.on y)) e)
    · intro y
      constructor
      · rintro ⟨x, rfl⟩; rw [cp_comp, ← k]; exact c.on x
      intro hy
      obtain ⟨x, rfl⟩ := H.surj y
      obtain ⟨x, rfl⟩ := (c.mem _).mpr ((k _).mpr hy)
      exact ⟨x, cp_comp ..⟩
  obtain ⟨T⟩ := p.tube c
  obtain ⟨T'⟩ := d.tube c'
  have e := T.natural T' k base rfl (fit_square Z) (fiber_proj ..)
    (fun x q hq => by rw [value_fiber_square, sq, hq])
  have := iso_square Z
  have : IsIso (k.map ≫ T'.iso.hom) := by rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right _ T'.iso.hom

/-- Input to the arrangement extension theorem. -/
lemma Arrangement.reflects {G : Type} [Group G] (A : Arrangement G X)
    {r : G} (sq : r*r = 1) (hr : A.χ r = -1)
    (fix : ∀ x : X.cp, x.supp ∉ A.D ↔ (A.act r).cp x = x)
    (h : Coord (fun x => (A.act r).cp x = x) b v)
    (base : A.act r ≫ b = b) (neg : ∀ x, v ((A.act r).cp x) = -v x) :
    A.Reflects r := by
  refine ⟨sq, hr, ?_, ?_⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := X.cp_surj x
    exact congrArg cp.supp ((fix x).mp hx)
  rintro U _ hu hu' le rfl
  let j := X.openImm U
  let P : Zone (X.openSub U) := ⟨_, X.openIncl le, inferInstance⟩
  have e := A.onOpen_imm r hu
  have hp (x) : P.holds x ↔ (A.act r).cp (j.cp x) = j.cp x := by
    rw [← fix]
    change x ∉ Set.range (X.openIncl le).cp ↔ _
    refine not_congr ?_
    have hx : (j.cp x).supp ∈ U := (openImm_cp ..).mp ⟨x, rfl⟩
    have : (j.cp x).supp ∈ U ⊓ A.D ↔ (j.cp x).supp ∈ A.D :=
      ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [← this, ← openImm_cp]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (fac_cp (X.openIncl_imm le) _).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, j.inj_cp ((fac_cp (X.openIncl_imm le) _).trans hy)⟩
  have hc := h.pre (f := j) (by infer_instance) (fun x => (hp x).mp)
  have hp' (x) : P.holds x ↔ (A.onOpen r hu).cp x = x := by
    rw [hp, ← comm_cp e]
    exact j.inj_cp.eq_iff
  have k : Fits P P (A.onOpen r hu) := fun x => by
    rw [hp', hp', ← cp_comp, A.onOpen_involutive r sq, cp_id, eq_comm]
  refine (k.rel_eq (A.onOpen_incl r hu' hu le le)).trans (hc.negation k hp' ?_ ?_)
  · rw [← Category.assoc, e, Category.assoc, base]
  · intro x
    rw [Function.comp_apply, comm_cp e, neg]
    rfl

end OAI.NumberTheory.Transcendence.DAgm.Relative
