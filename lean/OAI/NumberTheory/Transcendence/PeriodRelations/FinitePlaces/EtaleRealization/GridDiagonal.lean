module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.DiagonalClass
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing

/-!
# Diagonal of a grid

Build the diagonal cocycle on a product of projective lines, with
both leading terms. This uses the weak generator on a line and the
line splitting theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD
open CategoryTheory Limits AlgebraicGeometry Et

variable {S P Z : Scheme.{0}} {l : ℕ} {m r : ℤ}

/-! ## Leading terms and multiplication by a line generator -/

namespace Span
variable {x y : Z ⟶ P} {z : cohom (ZMod l) Z m}
    {s s' : ℤ → Prop}

lemma post {Q : Scheme.{0}} {g : P ⟶ Q} (h : Span (x ≫ g) (y ≫ g) s z) :
    Span x y s z := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact .add a b
  | cup e hj a b =>
    rw [← pullH_pullH, ← pullH_pullH]
    exact .cup _ hj _ _

lemma mul_x (h : Span x y s z) (hs : ∀ i, s i → s' i)
    (c : cohom (ZMod l) P 2) (e : m + 2 = r) :
    Span x y s' (cupH e z (pullH _ x 2 c)) := by
  induction h with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact .zero
  | add _ _ a b => rw [map_add, LinearMap.add_apply]; exact .add a b
  | @cup i j w hj a b =>
    rw [cupH_assoc _ rfl, cup_comm_two (i := j),
      ← cupH_assoc rfl _ (by omega : i + 2 + j = r), ← pullH_cupH]
    exact .cup _ (hs j hj) _ _

lemma mul_y (h : Span x y s z) (hs : ∀ i, s i → s' (i+2))
    (c : cohom (ZMod l) P 2) (e : m + 2 = r) :
    Span x y s' (cupH e z (pullH _ y 2 c)) := by
  induction h with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact .zero
  | add _ _ a b => rw [map_add, LinearMap.add_apply]; exact .add a b
  | @cup i j w hj a b =>
    rw [cupH_assoc _ rfl, ← pullH_cupH]
    exact .cup _ (hs j hj) _ _

variable {t : cohom (ZMod l) P m}

lemma leading_left (c : cohom (ZMod l) P 2) (e : m + 2 = r)
    (h : Span x y (0 < ·) (z - pullH _ x m t)) :
    Span x y (0 < ·) (cupH e z (pullH _ x 2 c + pullH _ y 2 c) -
      pullH _ x r (cupH e t c)) := by
  rw [pullH_cupH, ← sub_add_cancel z (pullH _ x m t),
    map_add (cupH e), LinearMap.add_apply, map_add, map_add, add_sub_assoc,
    add_sub_cancel_left]
  exact .add (.add (h.mul_x (fun _ => id) c e)
    (h.mul_y (fun _ hj => by omega) c e)) (.cup _ (by decide) _ _)

lemma leading_right (c : cohom (ZMod l) P 2) (e : m + 2 = r)
    (h : Span x y (· < m) (z - pullH _ y m t)) :
    Span x y (· < r) (cupH e z (pullH _ x 2 c + pullH _ y 2 c) -
      pullH _ y r (cupH e t c)) := by
  rw [pullH_cupH, ← sub_add_cancel z (pullH _ y m t),
    map_add (cupH e), LinearMap.add_apply, map_add, map_add, add_sub_assoc, add_sub_cancel_right]
  refine .add (.add (h.mul_x (fun _ hj => by omega) c e)
    (h.mul_y (fun _ hj => by omega) c e)) ?_
  rw [cup_comm_two]
  exact .cup _ (by omega) _ _

end Span

/-! ## Inductive step in diagonal identity -/

abbrev stalkEv (l : ℕ) (p : Z.GeomPt) :=
  (coeff (ZMod l) Z).god.globalEval p

def OnEq (x y : Z ⟶ P) (z : (cochain (ZMod l) Z).E m) : Prop :=
  ∀ p : Z.GeomPt, p.hom ≫ x ≠ p.hom ≫ y → (stalkEv l p).f _ z = 0

lemma onEq [P.IsSeparated] {x y : Z ⟶ P} {z : (cochain (ZMod l) Z).E m}
    (h : CxSh.Supported (Set.range (equalizer.ι x y)) z) : OnEq x y z := by
  intro p hp
  refine h p fun hm => hp ?_
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced p.hom (equalizer.ι x y) (by
    rintro _ ⟨s,rfl⟩; rwa [Subsingleton.elim s default])
  rw [← hg, Category.assoc, Category.assoc, equalizer.condition]

def HasDiagonal (l : ℕ) (f : P ⟶ S) (m : ℤ) : Prop :=
  ∃ t : cohom (ZMod l) P m, t ≠ 0 ∧ ∀ {Z : Scheme.{0}} (x y : Z ⟶ P),
    x ≫ f = y ≫ f →
    ∃ z, (cochain (ZMod l) Z).Cycle z ∧ OnEq x y z ∧
      Span x y (0 < ·) ((cochain _ _).cl z - pullH _ x m t) ∧
      Span x y (· < m) ((cochain _ _).cl z - pullH _ y m t)

open ProjectiveLine in
lemma HasDiagonal.line [S.IsSeparated] {f : P ⟶ S} (h : HasDiagonal l f m)
    [EtIntegralBC.{1}] [EtProperBaseChange.{0}] [Fact l.Prime]
    (G : EtLineGenerator l) (ζ : KummerRoot.On l S) (e : m + 2 = r) :
    HasDiagonal l (π P ≫ f) r := by
  obtain ⟨t,ht,dd⟩ := h
  let c := G.c (ζ.pull f)
  refine ⟨cupH e (pullH _ (π P) m t) c, fun he => ht ?_, ?_⟩
  · apply (G.split (ζ.pull f)).cup_injective e
    simpa [c] using he
  intro Z x y w
  obtain ⟨a,ca,sa,hx,hy⟩ := dd (x ≫ π P) (y ≫ π P) (by simpa)
  have v : (x ≫ map f) ≫ π S = (y ≫ map f) ≫ π S := by
    rw [Category.assoc,Category.assoc,map_π,w]
  have : (ProjectiveLine S).IsSeparated := by
    constructor; rw [← terminal.comp_from (π S)]; infer_instance
  obtain ⟨b,cb,vb,sb⟩ := G.supported_equalizer ζ v
  refine ⟨_, (cupMul Z (ZMod l)).cycle e ca cb, ?_, ?_⟩
  · intro p hp
    change (((coeffCupMul Z (ZMod l)).god.app p).f e
      ((stalkEv l p).f _ a)) ((stalkEv l p).f _ b) = 0
    by_cases u : p.hom ≫ x ≫ π P = p.hom ≫ y ≫ π P
    · rw [onEq sb p ?_, map_zero]
      intro e'
      exact hp ((isPullback_map f).hom_ext (by simpa) (by simpa))
    · rw [sa p u, map_zero]
      rfl
  · rw [← cupH_cl e ca cb, vb, ← pullH_pullH, ← pullH_pullH, G.naturalH]
    constructor
    · apply Span.leading_left
      rw [pullH_pullH]
      exact hx.post
    · apply Span.leading_right
      rw [pullH_pullH]
      exact hy.post

lemma HasDiagonal.of_point [ConnectedSpace S] [Fact l.Prime] :
    HasDiagonal l (𝟙 S) 0 := by
  refine ⟨constClass _ 1, (map_ne_zero_iff _ (bijective_constClass ..).1).mpr one_ne_zero, ?_⟩
  intro Z x y w
  simp only [Category.comp_id] at w
  subst y
  obtain ⟨z,hz,v⟩ := Cx.cl_surj (constClass Z (1 : ZMod l))
  refine ⟨z,hz,fun _ h => absurd rfl h,?_⟩
  rw [v, pullH_constClass, sub_self]
  exact ⟨.zero,.zero⟩

variable {k : Type} [Field k] [IsAlgClosed k]

lemma HasDiagonal.leading {f : P ⟶ Sp k} [IsProper f] (h : HasDiagonal l f m) :
    ∃ (D : Diag l m P) (t : cohom (ZMod l) P m), D.Leading t := by
  obtain ⟨t,ht,dd⟩ := h
  obtain ⟨z,hz,sz,hx,hy⟩ := dd (pullback.snd f f) (pullback.fst f f) pullback.condition.symm
  have sup : CxSh.Supported (Set.range (pullback.diagonal f)) z := by
    intro p hp
    refine sz p fun e => hp ⟨(p.hom ≫ pullback.snd f f) default, ?_⟩
    rw [← Scheme.Hom.comp_apply, show (p.hom ≫ pullback.snd f f) ≫ pullback.diagonal f = p.hom by
      exact pullback.hom_ext (by simpa) (by simp)]
    rfl
  exact ⟨⟨_,f,inferInstance,fun p => (isStrictCenter_field _).etCenter,
    _,_,_,IsPullback.of_hasPullback f f,_,inferInstance,
    pullback.diagonal_snd f,pullback.diagonal_fst f,z,hz,sup⟩,t,ht,hx,hy⟩

/-! ## Splitting the affine chart

Adapted from Deep.ProjectiveLine.ChartFacts for a sum of indices,
here for Fin.succ. -/

section
open AffineSpace
variable (S) (n : ℕ)

def drop : 𝔸(Fin (n+1); S) ⟶ 𝔸(Unit; 𝔸(Fin n; S)) :=
  homOfVector (reindex Fin.succ S) (fun _ => coord S 0)

@[reassoc] lemma drop_over :
    drop S n ≫ 𝔸(Unit; 𝔸(Fin n; S)) ↘ 𝔸(Fin n; S) = reindex Fin.succ S :=
  homOfVector_over ..

lemma drop_coord :
    (drop S n).appTop (coord 𝔸(Fin n; S) ()) = coord S 0 :=
  homOfVector_appTop_coord ..

instance : IsIso (drop S n) := by
  refine ⟨homOfVector
      (𝔸(Unit; 𝔸(Fin n; S)) ↘ 𝔸(Fin n; S) ≫ 𝔸(Fin n; S) ↘ S)
      (Fin.cons (coord _ ()) (fun j => (𝔸(Unit; 𝔸(Fin n; S)) ↘
        𝔸(Fin n; S)).appTop (coord S j))), ?_, ?_⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, homOfVector_over, drop_over_assoc,
        reindex_over, Category.id_comp]
    · intro i
      rw [Scheme.Hom.comp_appTop_apply, homOfVector_appTop_coord,
        Scheme.Hom.id_appTop_apply]
      cases i using Fin.cases
      · rw [Fin.cons_zero, drop_coord]
      · rw [Fin.cons_succ, ← Scheme.Hom.comp_appTop_apply, drop_over,
          reindex_appTop_coord]
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, drop_over, Category.id_comp]
      apply AffineSpace.hom_ext
      · rw [Category.assoc, reindex_over, homOfVector_over]
      intro j
      rw [Scheme.Hom.comp_appTop_apply, reindex_appTop_coord,
        homOfVector_appTop_coord, Fin.cons_succ]
    · rintro ⟨⟩
      rw [Scheme.Hom.comp_appTop_apply, drop_coord, homOfVector_appTop_coord,
        Fin.cons_zero, Scheme.Hom.id_appTop_apply]

lemma affine_succ : 𝔸(Fin (n+1); S) ↘ S =
    drop S n ≫ 𝔸(Unit; 𝔸(Fin n; S)) ↘ 𝔸(Fin n; S) ≫ 𝔸(Fin n; S) ↘ S := by
  rw [drop_over_assoc, reindex_over]

end

lemma qiso_pull_iso (g : S ⟶ Z) [IsIso g] :
    (pull (ZMod l) g).Qiso :=
  Cx.iso_qiso ((via (𝟭 _) (ZMod l)).mapIso (asIso g).op)

lemma affine_qiso [EtHomotopy] (hl : (l : k) ≠ 0) (n : ℕ) :
    (pull (ZMod l) (𝔸(Fin n; Sp k) ↘ (Sp k))).Qiso := by
  induction n with
  | zero => exact qiso_pull_iso _
  | succ n ih =>
    rw [affine_succ, pull_comp, pull_comp]
    exact (qiso_pull_iso _).comp ((EtHomotopy.qiso (𝔸(Fin n; Sp k) ↘ Sp k) hl).comp ih)

lemma affine_vanish [EtHomotopy] (hl : (l : k) ≠ 0) (n : ℕ) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (cohom (ZMod l) 𝔸(Fin n; Sp k) i) := by
  have h : (augMap (Sp k) (ZMod l)).Qiso := Hirsch.qiso_constant
    ⟨0,fun _ h => Cx.single.subsingleton h.ne⟩ (p := OverPoint.ofPoint default)
    (isStrictCenter_field _).etCenter
  have : Subsingleton ((Cx.single 0 (ZMod l)).E i) := Cx.single.subsingleton hi
  exact ((affine_qiso hl n).comp h i).2.subsingleton

open ProjectiveLine in
/-- A proper grid, compactifying affine space. -/
theorem exists_grid [EtIntegralBC.{1}] [EtProperBaseChange.{0}]
    [EtHasLineGenerator] [Fact l.Prime] (hl : (l : k) ≠ 0) (n : ℕ) :
    ∃ (P : Scheme.{0}) (f : P ⟶ Sp k) (j : 𝔸(Fin n; Sp k) ⟶ P),
      IsProper f ∧ IsOpenImmersion j ∧ j ≫ f = 𝔸(Fin n; Sp k) ↘ Sp k ∧
      HasDiagonal l f (2*n) := by
  induction n with
  | zero =>
    exact ⟨_,𝟙 _,_,inferInstance,inferInstance,Category.comp_id _,
      by simpa using (HasDiagonal.of_point (l := l) (S := Sp k))⟩
  | succ n ih =>
    obtain ⟨P,f,j,_,_,w,h⟩ := ih
    obtain ⟨ζ⟩ := KummerRoot.nonempty_of_sepClosed hl
    obtain ⟨G⟩ := EtHasLineGenerator.nonempty l (Fact.out (p := l.Prime)).one_lt
    have : IsOpenImmersion (map j) :=
      MorphismProperty.of_isPullback (isPullback_map j).flip inferInstance
    refine ⟨_,π P ≫ f,drop _ _ ≫ ofAffine _ 0 ≫ map j,inferInstance,
      inferInstance,?_,h.line G ζ.sp (by omega)⟩
    rw [Category.assoc, Category.assoc, map_π_assoc, ofAffine_π_assoc, w]
    exact (affine_succ ..).symm

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD
