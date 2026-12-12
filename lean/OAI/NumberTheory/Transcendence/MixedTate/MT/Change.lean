module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.ChangeLaw
public import OAI.NumberTheory.Transcendence.MixedTate.DA.System
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsModel
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ordered
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsFields
import OAI.NumberTheory.Transcendence.MixedTate.DAK.ContinuityProof

/-!
# Injectivity and descent in changing fields

On maps between shifted Tates we prove injectivity using K-theory.
For a finite extension this follows from Galois descent; in general
specialize the finitely many matrices witnessing the vanishing of a
base-changed class at a closed point.
-/

noncomputable section
open Function CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

namespace KTheory.RingKModel

open Cx Stable

variable (M : RingKModel)
variable {k l : Type} [Field k] [Field l] [CharZero k]

section
variable {C : Type*} [Category* C] {P : ℕ → C ⥤ Cx}
  (t : ∀ n, P n ⟶ P (n+1)) {a b : C} (f : a ⟶ b)

/-- Kernel elements in a telescope already come from some stage kernel. -/
lemma kernel_stage {i} (x : ((telF t).obj a).H i)
    (h : ((telF t).map f).H _ x = 0) :
    ∃ n y, ((telF.ι t n).app a).H _ y = x ∧ ((P n).map f).H _ y = 0 := by
  let s (c) (n) := (t n).app c
  obtain ⟨n, y, rfl⟩ := tel.H_surj (s a) x
  have nat {m} (p : n ≤ m) :
      tel.step (s a) p ≫ (P m).map f = (P n).map f ≫ tel.step (s b) p := by
    induction p with
    | refl => rw [tel.step_refl, tel.step_refl]; exact (Category.id_comp _).trans (Category.comp_id _).symm
    | @step m p ih =>
      rw [tel.step_succ _ p, tel.step_succ _ p]
      change (_ ≫ (t m).app a) ≫ _ = _ ≫ _ ≫ (t m).app b
      rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, ih, Category.assoc]
  erw [telF_map, tel.map_ι_H] at h
  obtain ⟨m, p, e⟩ := (tel.isHColim (s b) i).eq (h.trans (map_zero _).symm)
  rw [map_zero] at e
  exact ⟨m, _, tel.ι_step_H (s a) p y, by
    rw [← AddMonoidHom.comp_apply, ← comp_H, nat p, comp_H]
    exact e⟩
end

omit [CharZero k] in
lemma inj_comp {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) {i}
    (h : Injective ((M.map (algebraMap k S)).H i)) :
    Injective ((M.map (algebraMap k R)).H i) := by
  rw [← show f.toRingHom.comp (algebraMap k R) = algebraMap k S from RingHom.ext f.commutes,
    M.map_comp, comp_H, AddMonoidHom.coe_comp] at h
  exact Injective.of_comp h

open Polynomial

/-- For finite extensions pass through a Galois cover. -/
lemma inj_finite [Algebra k l] [FiniteDimensional k l] (i) :
    Injective ((M.map (algebraMap k l)).H i) := by
  let b := Field.powerBasisOfFiniteOfSeparable k l
  have s := Algebra.IsSeparable.isSeparable k b.gen
  obtain ⟨R, _, f, x, o⟩ := BG.exists_ordered (minpoly.monic b.isIntegral_gen) s rfl
  let j : Fin (minpoly k b.gen).natDegree := ⟨0, minpoly.natDegree_pos b.isIntegral_gen⟩
  let := f.toAlgebra
  obtain ⟨I, _, _, σ, g⟩ := o.isGal s
  exact inj_comp M (b.lift (x j) (by
    change eval₂ f _ _ = _
    rw [← eval_map, o.split]
    exact BG.linear_root x j)) (M.gal g i).1

lemma inj_ft {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] [Algebra.FiniteType k R]
    (i) : Injective ((M.map (algebraMap k R)).H i) := by
  obtain ⟨m, _⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  exact inj_comp M (Ideal.Quotient.mkₐ k m) (inj_finite M i)

open Matrix
section
omit [CharZero k]
variable [Algebra k l] (k)

abbrev small (s : Finset l) := Algebra.adjoin k (s : Set l)
abbrev val (s : Finset l) := (small k s).val.toRingHom

variable {m : Type} [Fintype m] [DecidableEq m]

lemma subrange {A B : Subalgebra k l} (h : A ≤ B) :
    Set.range (GeneralLinearGroup.map (n := m) A.val.toRingHom) ⊆
      Set.range (GeneralLinearGroup.map B.val.toRingHom) := by
  rintro _ ⟨g, rfl⟩
  exact ⟨GeneralLinearGroup.map (Subalgebra.inclusion h).toRingHom g, Units.ext rfl⟩

lemma ofentries (A : Subalgebra k l) (g : GL m l)
    (h : ∀ i j, g i j ∈ A) (h' : ∀ i j, g⁻¹ i j ∈ A) :
    g ∈ Set.range (GeneralLinearGroup.map A.val.toRingHom) := by
  let a : Matrix m m A := of fun i j => ⟨_, h i j⟩
  let b : Matrix m m A := of fun i j => ⟨_, h' i j⟩
  have inj : Injective (A.val.toRingHom.mapMatrix (m := m)) :=
    Matrix.map_injective Subtype.val_injective
  exact ⟨⟨a, b, inj (by rw [map_mul, map_one]; exact g.val_inv),
    inj (by rw [map_mul, map_one]; exact g.inv_val)⟩, Units.ext rfl⟩

lemma covers (g : GL m l) :
    ∃ s, g ∈ Set.range (GeneralLinearGroup.map (val k s)) := by
  classical
  let t (f : GL m l) := Finset.univ.image (fun ij : m × m => f ij.1 ij.2)
  have ent (f) (i j) : (f : GL m l) i j ∈ t f :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  exact ⟨t g ∪ t g⁻¹, ofentries k _ _
    (fun i j => Algebra.subset_adjoin (Finset.mem_union_left _ (ent g i j)))
    (fun i j => Algebra.subset_adjoin (Finset.mem_union_right _ (ent g⁻¹ i j)))⟩

lemma union {i} (x : (Chains (GL m l)).E i) :
    ∃ s y, (chainsMap (GeneralLinearGroup.map (val k s))).f _ y = x := by
  classical
  refine chains_union (fun s => GeneralLinearGroup.map (val k s)) ?_ (covers k) x
  exact Monotone.directed_le (fun _ _ h => subrange k (Algebra.adjoin_mono h))

abbrev gl {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :=
  chainsMap (GeneralLinearGroup.map (n := m) f)

/-- A class in group homology dying in the extension already dies
 over some finite type subalgebra: the bounding chain lifts there. -/
lemma kernel_small {i} (x : (Chains (GL m k)).H i)
    (z : (gl (algebraMap k l)).H _ x = 0) :
    ∃ A : Subalgebra k l, A.FG ∧ (gl (algebraMap k A)).H _ x = 0 := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [Hom.H_cl _ hx, cl_eq_zero (hx.map _)] at z
  obtain ⟨y, hy⟩ := z
  obtain ⟨s, y, rfl⟩ := union k y
  let A := small k s
  let v := GeneralLinearGroup.map (n := m) (val k s)
  have inj : Injective v := by
    intro a b h
    exact Units.ext (Matrix.map_injective (f := val k s) Subtype.val_injective (congrArg Units.val h))
  refine ⟨A, ⟨s, rfl⟩, ?_⟩
  rw [Hom.H_cl _ hx, cl_eq_zero (hx.map _)]
  refine ⟨y, chainsMap_injective inj _ ?_⟩
  rw [← Hom.comm, hy, ← AddMonoidHom.comp_apply, ← comp_f, gl, gl, ← chainsMap_comp]
  rfl

abbrev arrow (T : Type) [CommRing T] [Algebra k T] :=
  CommRingCat.ofHom (algebraMap k T)

lemma kernel_GL (n : ℕ) {i} (x : ((GLChains n).obj (.of k)).H i)
    (z : ((GLChains n).map (arrow k l)).H _ x = 0) :
    ∃ A : Subalgebra k l, A.FG ∧ ((GLChains n).map (arrow k A)).H _ x = 0 := by
  rw [GLChains_map] at z
  obtain ⟨A, f, h⟩ := kernel_small k (l := l) (m := Rows n) x z
  exact ⟨A, f, by rw [GLChains_map]; exact h⟩
end

/-- Compare with telescopes to reduce vanishing over the extension to
 vanishing over a finite type algebra. -/
public lemma field_injective (f : k →+* l) (i) :
    Injective ((M.map f).H i) := by
  let := f.toAlgebra
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨x, rfl⟩ := (M.tau_local k i).2 x
  rw [← AddMonoidHom.comp_apply, ← comp_H, ← M.tau_nat, comp_H, AddMonoidHom.comp_apply] at hx
  obtain ⟨n, y, h, z⟩ := kernel_stage glStep (arrow k l) x
    (M.tau_injective _ _ (hx.trans (map_zero _).symm))
  obtain ⟨A, fg, e⟩ := kernel_GL k n y z
  have := A.fg_iff_finiteType.mp fg
  change ((intoTelGL n).app _).H _ y = x at h
  apply inj_ft (k := k) (R := A) M i
  rw [map_zero, ← h]
  calc
    _ = (M.tau A).H _ (((TelGL.map (arrow k A)).H _)
          (((intoTelGL n).app _).H _ y)) := by
            rw [← AddMonoidHom.comp_apply, ← comp_H, ← M.tau_nat, comp_H]; rfl
    _ = 0 := by
      rw [show (TelGL.map (arrow k A)).H i (((intoTelGL n).app _).H _ y) = 0 by
          rw [← AddMonoidHom.comp_apply, ← comp_H, ← NatTrans.naturality, comp_H,
            AddMonoidHom.comp_apply, e, map_zero], map_zero]

end KTheory.RingKModel

namespace MT.ChangeProof
open Preadditive Limits

/-! Dévissage: FF on hearts given injectivity on pure maps. -/

variable {A B : Scene} {X Y Z W : A.C} {a b : ℕ} {i j : ℤ} (F : A.C ⥤ B.C) [F.Additive]

lemma lexact (W : A.C) {f : X ⟶ Y} {g : Y ⟶ Z} (p : TPair f g) :
    Exact (leftComp W g) (leftComp W f) := fun _ => by
  constructor
  · intro h; obtain ⟨_, rfl⟩ := p.desc h; exact ⟨_, rfl⟩
  · rintro ⟨_, rfl⟩; exact ((Category.assoc ..).symm.trans (by rw [p.zero, zero_comp]))

lemma rexact (W : A.C) {f : X ⟶ Y} {g : Y ⟶ Z} (p : TPair f g) :
    Exact (rightComp W f) (rightComp W g) := fun _ => by
  constructor
  · intro h; obtain ⟨_, rfl⟩ := p.lift h; exact ⟨_, rfl⟩
  · rintro ⟨_, rfl⟩; exact (Category.assoc ..).trans (by rw [p.zero, comp_zero])

lemma squareL (W : A.C) (f : X ⟶ Y) :
    (leftComp _ (F.map f)).comp F.mapAddHom = F.mapAddHom.comp (leftComp W f) :=
  AddMonoidHom.ext fun _ => (F.map_comp ..).symm

lemma squareR (W : A.C) (f : X ⟶ Y) :
    (rightComp _ (F.map f)).comp F.mapAddHom = F.mapAddHom.comp (rightComp W f) :=
  AddMonoidHom.ext fun _ => (F.map_comp ..).symm

/-- Truncated FF range for the four lemma. -/
def Band (X Y : A.C) : Prop :=
  ∀ (i j : ℤ) {P Q : A.C}, (P ≅ X⟦i⟧) → (Q ≅ Y⟦j⟧) →
    (j ≤ i+1 → Injective (F.mapAddHom (X := P) (Y := Q))) ∧
    (j ≤ i → Surjective (F.mapAddHom (X := P) (Y := Q)))

variable {F}

def e (X : A.C) (i j : ℤ) : (X⟦i⟧)⟦j⟧ ≅ X⟦i+j⟧ := ((shiftFunctorAdd _ i j).app X).symm

lemma extL (h : Pairs F) (t : TVert X Y Z) (x : Band F X W) (z : Band F Z W) :
    Band F Y W := by
  intro i j P Q a b
  obtain ⟨f, g, p⟩ := (t.shift i).transport (Iso.refl _) a.symm (Iso.refl _)
  have u := x i j (Iso.refl _) b
  have v := z i j (Iso.refl _) b
  constructor <;> intro l
  · obtain ⟨d, r⟩ := p.right
    exact AddMonoidHom.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _
      (squareL F Q d) (squareL F Q g) (squareL F Q f)
      (lexact Q r) (lexact Q p) (lexact _ (h r))
      ((x _ _ (e _ _ _) b).2 l) (v.1 l) (u.1 l)
  · obtain ⟨d, r⟩ := p.left
    exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _ _
      (squareL F Q g) (squareL F Q f) (squareL F Q d)
      (lexact Q r) (lexact _ (h p)) (lexact _ (h r))
      (v.2 l) (u.2 l) ((z _ _ (e _ _ _) b).1 (by omega))

lemma extR (h : Pairs F) (t : TVert X Y Z) (x : Band F W X) (z : Band F W Z) :
    Band F W Y := by
  intro i j P Q a b
  obtain ⟨f, g, p⟩ := (t.shift j).transport (Iso.refl _) b.symm (Iso.refl _)
  have u := x i j a (Iso.refl _)
  have v := z i j a (Iso.refl _)
  constructor <;> intro l
  · obtain ⟨d, r⟩ := p.left
    exact AddMonoidHom.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _
      (squareR F P d) (squareR F P f) (squareR F P g)
      (rexact P r) (rexact P p) (rexact _ (h r))
      ((z _ _ a (e _ _ _)).2 (by omega)) (u.1 l) (v.1 l)
  · obtain ⟨d, r⟩ := p.right
    exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _ _
      (squareR F P f) (squareR F P g) (squareR F P d)
      (rexact P r) (rexact _ (h p)) (rexact _ (h r))
      (u.2 l) (v.2 l) ((x _ _ a (e _ _ _)).1 (by omega))

lemma dev (h : Pairs F) (pureBand : ∀ m n, Band F (A.T m) (A.T n))
    (x : A.heart X) (y : A.heart Y) : FFAt F X Y := by
  suffices r : Band F X Y from
    let s := r 0 0 ((shiftFunctorZero _ _).symm.app X) ((shiftFunctorZero _ _).symm.app Y)
    ⟨s.1 (by decide), s.2 le_rfl⟩
  induction x with
  | zero z =>
    intro i j P Q a _
    have p := ((shift_pairs i).map_isZero z).of_iso a
    exact ⟨fun _ _ _ _ => p.eq_of_src .., fun _ _ => ⟨0, (h.map_isZero p).eq_of_src ..⟩⟩
  | ext t _ _ r s => exact extL h t r s
  | line m =>
    induction y with
    | zero z =>
      intro i j P Q _ b
      have q := ((shift_pairs j).map_isZero z).of_iso b
      exact ⟨fun _ _ _ _ => q.eq_of_tgt .., fun _ _ => ⟨0, (h.map_isZero q).eq_of_tgt ..⟩⟩
    | ext t _ _ r s => exact extR h t r s
    | line n => exact pureBand m n

def Inj (F : A.C ⥤ B.C) (X Y : A.C) := Injective (F.map (X := X) (Y := Y))

def PureInj (F : A.C ⥤ B.C) : Prop :=
  ∀ ⦃a b i j X Y⦄, A.Pole X a i → A.Pole Y b j → Inj F X Y

/-! With range upstairs, descend full faithfulness between hearts
and range. The only remaining input is injectivity on maps between
shifted Tates. -/
lemma off (h : A.Basic) (r : OneRange A.T) (x : A.Pole X a i) (y : A.Pole Y b j)
    (ne : j ≠ i ∨ a ≠ b) (ne' : j ≠ i+1) : Vanish X Y := by
  intro f
  obtain ⟨g, c⟩ := Copy.exists_left f x.some.symm y.some.symm
  by_cases t : j = i
  · subst j
    rcases lt_or_gt_of_ne (ne.resolve_left (not_not.mpr rfl)) with l | l
    · rcases r.simple_shift _ _ g with z | z
      · exact c.zero z
      · have := c.isIso z
        rw [← cancel_mono (inv f), h.vanish y x l (inv f), comp_zero, comp_zero]
    · exact h.vanish x y l f
  · exact c.zero (r.off _ _ t ne' _)

section
variable (hb : B.Basic) (r : OneRange B.T) (u : A.Carries B F) (q : PureInj F)
include hb r u q

lemma pureBand (m n : ℕ) : Band F (A.T m) (A.T n) := by
  intro i j P Q a b
  have x : A.Pole P m i := ⟨a⟩
  have y : A.Pole Q n j := ⟨b⟩
  refine ⟨fun _ => q x y, ?_⟩
  intro l f
  by_cases e : j ≠ i ∨ m ≠ n
  · exact ⟨0, (map_zero _).trans (off hb r (u.pole x) (u.pole y) e (by omega) f).symm⟩
  push Not at e
  obtain ⟨rfl, rfl⟩ := e
  let d := x.to y
  obtain ⟨c, h⟩ := hb.scalar (u.pole x) (f ≫ F.map d.inv)
  exact ⟨c • d.hom, by
    change F.map _ = _
    rw [← cancel_mono (F.map d.inv), h, F.map_smul, Linear.smul_comp,
      ← F.map_comp, d.hom_inv_id, F.map_id]⟩

lemma pull_off (x : A.Pole X a i) (y : A.Pole Y b j)
    (ne : j ≠ i ∨ a ≠ b) (ne' : j ≠ i+1) : Vanish X Y :=
  fun _ => q x y ((off hb r (u.pole x) (u.pole y) ne ne' _).trans (F.map_zero ..).symm)

lemma range (ha : A.Basic) : OneRange A.T where
  simple m n f := by
    by_cases e : m = n
    · subst n
      exact simple_end (ha.dim_end (A.line _)) f
    · exact .inl (pull_off hb r u q (A.line _) (A.line _) (.inr e) (by decide) _)
  vanish m n i ne ne' := pull_off hb r u q (A.line _) (A.pole _ _) (.inl ne) (by omega)
end

/-- For that injectivity, use cancellation to reduce to maps from twist 0. -/
lemma pure (ha : A.Basic) (hb : B.Basic) (u : A.Carries B F)
    (t : A.tw ⋙ F ≅ F ⋙ B.tw)
    (base : ∀ {X Y b i j}, A.Pole X 0 i → A.Pole Y b j →
      ∀ f : X ⟶ Y, F.map f = 0 → f = 0) :
    PureInj F := by
  intro a b i j X Y x y
  apply (injective_iff_map_eq_zero F.mapAddHom).mpr
  change ∀ f, F.map f = 0 → f = 0
  induction a generalizing b X Y with
  | zero => exact base x y
  | succ a ih =>
    intro f z
    cases b with
    | zero => exact ha.vanish x y (by omega) f
    | succ b =>
      have p := A.pole a i
      have q := A.pole b j
      obtain ⟨g, c⟩ := Copy.exists_left f ((ha.tw p).to x) ((ha.tw q).to y)
      obtain ⟨g, rfl⟩ := (ha.ff p q).2 g
      have e := (Copy.nat t g).zero ((c.symm.map F).zero z)
      have w := (hb.ff (u.pole p) (u.pole q)).1 (e.trans (B.tw.map_zero ..).symm)
      exact c.zero (by rw [ih p q g w, Functor.map_zero])

open AlgebraicGeometry DAK DAgm KStage KTheory

variable {k l : Type} [Field k] [Field l] [CharZero k]
variable [HasSystems] (M : RingKModel) (w : KTheory.Stable.UnitsQiso) (u : k →+* l)
include M w

/-- Apply injectivity for the field K-group using the direct-summand
 description of motivic cohomology. -/
lemma group {i n} (x : TGroup k i n) (z : (Over.bc u).map x = 0) : x = 0 := by
  obtain ⟨S⟩ := HasSystems.ne k
  obtain ⟨U⟩ := HasSystems.ne l
  obtain ⟨_, h⟩ := Over.compatible u M S U i n
  apply (S.symbol_splitting M w i).injective n
  rw [map_zero]
  apply RingKModel.field_injective M u
  rw [map_zero, h, z, zero_comp, comp_zero, map_zero]

lemma base {X Y} (x : (daStage k).Pole X 0 i) (y : (daStage k).Pole Y b j)
    (f : X ⟶ Y) (z : (Over.bc u).map f = 0) : f = 0 := by
  let n := 2*(b:ℤ)-j
  have t : (Over.bc u).map (f⟦n⟧') = 0 :=
    (Copy.nat ((Over.bc u).commShiftIso n) f).symm.zero (by
      rw [Functor.comp_map, z, Functor.map_zero])
  obtain ⟨g, c⟩ := Copy.exists_left (f⟦n⟧') (x.shift n rfl).some.symm
    (standard k b ≪≫ (y.shift n (by dsimp [n]; omega)).some.symm)
  have e := group M w u g ((c.map (Over.bc u)).symm.zero t)
  exact (shiftFunctor _ n).map_injective ((c.zero e).trans (Functor.map_zero ..).symm)

lemma result [FieldFacts] [TwistCancel] (r : Range l) : Change (Sp.map u) := by
  have : CharZero l := charZero_of_injective_ringHom u.injective
  have h := carries (Sp.map u)
  have q := pure (basic k) (basic l) h (twistBase _) (fun x y => base M w u x y)
  exact ⟨range (basic l) r h q (basic k), fun a b =>
    dev h.pairs (pureBand (basic l) r h q) (isMT_iff.mp a) (isMT_iff.mp b)⟩

end MT.ChangeProof

open AlgebraicGeometry MT DAK KTheory

public theorem assemblyStepChange :
    HasSystems → HasRingKModel → KTheory.Stable.UnitsQiso →
    FieldFacts → TwistCancel → ChangeLaw := by
  rintro _ ⟨M⟩ w _ _
  exact ⟨fun u r => by rw [← Sp.map_pre u]; exact ChangeProof.result M w _ r⟩

end OAI.NumberTheory.Transcendence.MixedTate
