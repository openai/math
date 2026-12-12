module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Lines
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Bijective Injective Surjective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

open Space Lines

variable {X Y Z X' Y' : RingSpace}
variable {R S : CommRingCat.{0}} {n : ℕ}

@[implicit_reducible]
def interval : RingSpace := forget _

@[implicit_reducible]
def torus : RingSpace where
  obj R := Rˣ
  map f := ↾(Units.map f.hom.toMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

namespace torus

def one (X : RingSpace) : X ⟶ torus :=
  hom (fun _ _ => (1 : _ˣ))
    (fun _ _ f _ => (map_one (Units.map f.hom.toMonoidHom)).symm)

def negOne (X : RingSpace) : X ⟶ torus :=
  hom (fun _ _ => (-1 : _ˣ))
    (fun _ _ f _ => Units.ext (by change -1 = f.hom (-1); simp))

abbrev atPt (a : X ⟶ torus) {R} (x : X.obj R) : Rˣ := a.app R x

lemma atPt_map (a : X ⟶ torus) (f : R ⟶ S) (x) :
    atPt a (X.map f x) = Units.map f.hom.toMonoidHom (atPt a x) :=
  a.naturality_apply f x

def mul (a b : X ⟶ torus) : X ⟶ torus :=
  hom (fun _ x => atPt a x * atPt b x)
    (fun _ _ f x => by rw [atPt_map, atPt_map, ← map_mul]; rfl)

def incl : torus ⟶ interval :=
  hom (fun _ x => x.val) (by intros; rfl)

end torus

structure ExcCut {j : X' ⟶ X} {k : Y' ⟶ Y} {a : X' ⟶ Y'} {b : X ⟶ Y}
    (_s : CommSq j a b k) : Prop where
  top R : Injective (j.app R)
  right R : Injective (b.app R)
  bot R : Injective (k.app R)
  pb {R : CommRingCat.{0}} (x) : b.app R x ∈ Set.range (k.app R) → x ∈ Set.range (j.app R)
  cover {R : CommRingCat.{0}} (y) (p : Ideal R) (hp : p.IsPrime) :
    ∃ r ∉ p, ∀ ⦃S : CommRingCat.{0}⦄ (f : R ⟶ S), IsUnit (f r) →
      Y.map f y ∈ Set.range (b.app S) ∨ Y.map f y ∈ Set.range (k.app S)

abbrev RingProbe := Probe CommRingCat.{0}

structure Geometric (F : RingProbe) : Prop where
  homotopy (X : RingSpace) (n i) : Bijective (F.push (p2 interval X) n i)
  root {X : RingSpace} (a : X ⟶ torus) (n i : ℤ) :
    ∃ (Y : RingSpace) (p : Y ⟶ X) (b : Y ⟶ torus), torus.mul b b = p ≫ a ∧
      Surjective (F.push p n i)
  excise {X Y X' Y' : RingSpace}
    {j : X' ⟶ X} {k : Y' ⟶ Y} {a : X' ⟶ Y'} {b : X ⟶ Y}
    (s : CommSq j a b k) (h : ExcCut s) (n i) : Bijective (F.rel s n i)

def endpoint (i : ℤ) (X : RingSpace) : X ⟶ interval ×ₚ X :=
  hom (fun R x => ((i : R), x)) (fun _ _ f _ => Prod.ext (map_intCast f.hom i).symm rfl)

lemma endpoint_sq (i : ℤ) (j : X' ⟶ X) :
    CommSq j (endpoint i X') (endpoint i X) (whisk interval j) := ⟨rfl⟩

variable {F : RingProbe}

namespace Geometric

variable (G : Geometric F)
include G

lemma combine (a b : X ⟶ Y) (h : interval ×ₚ X ⟶ Y)
    (h₀ : endpoint 0 X ≫ h = a) (h₁ : endpoint 1 X ≫ h = b) (n i) :
    F.push a n i = F.push b n i := by
  have e : F.push (endpoint 0 X) n i = F.push (endpoint 1 X) n i :=
    DFunLike.ext _ _ fun x => (G.homotopy X n i).injective (by
      rw [F.push_push, F.push_push]; rfl)
  rw [← h₀, ← h₁, F.push_comp, F.push_comp, e]

lemma pair_endpoint (j : X' ⟶ X) (n i) :
    F.rel (endpoint_sq 0 j) n i = F.rel (endpoint_sq 1 j) n i := by
  have s : CommSq (whisk interval j) (p2 _ _) (p2 _ _) j := ⟨rfl⟩
  ext x
  apply ((F.relMaps s n).right (G.homotopy _ _) (G.homotopy _ _) i).injective
  rw [F.rel_rel, F.rel_rel]
  rfl

end Geometric

namespace Lines

/-- Vectors; affine chart in Line. -/
@[implicit_reducible]
def Chart (n : ℕ) : RingSpace where
  obj R := Fin n → R
  map f := ↾fun v => f ∘ v
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def Punctured (n : ℕ) : RingSpace where
  obj R := {v : Fin (n+1) → R // (Ray.mk v).Good}
  map f := ↾fun v => ⟨f ∘ v.1, v.2.map f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def punct (n : ℕ) : Punctured n ⟶ Chart (n+1) :=
  hom (fun _ => Subtype.val) (by intros; rfl)

def chart (n : ℕ) : Chart n ⟶ Line n :=
  hom (fun _ v => ⟨_, Ray.chart_good v⟩)
    (fun _ _ f v => Subtype.ext (Ray.map_chart f v).symm)

def farChart (n : ℕ) : Punctured n ⟶ Far n :=
  hom (fun _ v => ⟨Ray.chart v.1, by rw [Ray.tail_chart]; exact v.2⟩)
    (fun _ _ f _ => Subtype.ext (Ray.map_chart f _).symm)

lemma chart_sq (Z : RingSpace) (n : ℕ) :
    CommSq (whisk Z (punct n)) (whisk Z (farChart n))
      (whisk Z (chart (n+1))) (whisk Z (far n)) := ⟨rfl⟩

lemma chart_cut (Z : RingSpace) (n : ℕ) : ExcCut (chart_sq Z n) where
  top _ _ _ h := Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h))
  right _ _ _ h := Prod.ext (congrArg Prod.fst h :)
    (Ray.chart_injective (congrArg Subtype.val (congrArg Prod.snd h) :))
  bot _ _ _ h := Prod.ext (congrArg Prod.fst h :)
    (Subtype.ext (congrArg Subtype.val (congrArg Prod.snd h) :))
  pb x h := by
    obtain ⟨y, e⟩ := h
    have ey : y.2.1 = Ray.chart x.2 := congrArg Subtype.val (congrArg Prod.snd e)
    exact ⟨(x.1, ⟨x.2, by rw [← Ray.tail_chart, ← ey]; exact y.2.2⟩), rfl⟩
  cover x p hp := by
    obtain ⟨a, ha, h⟩ := Ray.cover x.2.2 p hp
    refine ⟨a, ha, fun _ f hf => ?_⟩
    rcases h f hf with ⟨v, hv⟩ | hy
    · exact .inl ⟨(Z.map f x.1, v), Prod.ext rfl (Subtype.ext hv)⟩
    · exact .inr ⟨(Z.map f x.1, ⟨_, hy⟩), rfl⟩

def tail (n : ℕ) : Far n ⟶ Line n :=
  hom (fun _ x => ⟨_, x.2⟩)
    (fun _ _ f _ => Subtype.ext (Ray.map_tail f _).symm)

def pad (n : ℕ) : Line n ⟶ Far n :=
  hom (fun _ x => ⟨x.1.pad, by rw [Ray.tail_pad]; exact x.2⟩)
    (fun _ _ f _ => Subtype.ext (Ray.map_pad f _).symm)

def farScale (n : ℕ) : interval ×ₚ Far n ⟶ Far n :=
  hom (fun _ x => ⟨Ray.scale x.1 x.2.1, by rw [Ray.tail_scale]; exact x.2.2⟩)
    (fun _ _ f _ => Subtype.ext (Ray.map_scale f _ _).symm)

lemma tail_bijective (G : Geometric F) (Z : RingSpace) (n : ℕ) (d i) :
    Bijective (F.push (whisk Z (tail n)) d i) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨F.push (whisk Z (pad n)) d i, ?_, ?_⟩
  · let h : interval ×ₚ Z ×ₚ Far n ⟶ Z ×ₚ Far n :=
      pair (p2 _ _ ≫ p1 _ _) (pair (p1 _ _) (p2 _ _ ≫ p2 _ _) ≫ farScale n)
    have h₀ : endpoint 0 _ ≫ h = whisk Z (tail n) ≫ whisk Z (pad n) := by
      refine Space.ext fun R x => Prod.ext rfl (Subtype.ext ?_)
      change Ray.scale ((0 : ℤ) : R) x.2.1 = x.2.1.tail.pad
      rw [Int.cast_zero, Ray.scale_zero]
    have h₁ : endpoint 1 _ ≫ h = 𝟙 _ := by
      refine Space.ext fun R x => Prod.ext rfl (Subtype.ext ?_)
      change Ray.scale ((1 : ℤ) : R) x.2.1 = x.2.1
      rw [Int.cast_one, Ray.scale_one]
    intro x
    rw [F.push_push, G.combine _ _ h h₀ h₁, F.push_id]
    rfl
  · intro x
    have : whisk Z (pad n) ≫ whisk Z (tail n) = 𝟙 _ :=
      Space.ext fun _ x => Prod.ext rfl (Subtype.ext (Ray.tail_pad x.2.1))
    rw [F.push_push, this, F.push_id]
    rfl

lemma toRel_far_surjective (G : Geometric F) (Z : RingSpace) (d i) :
    Surjective (F.toRel (whisk Z (far 0)) d i) := by
  have eq : whisk Z (far 0) ≫ pair (p1 _ _) (base _ 0) = whisk Z (tail 0) :=
    Space.ext fun _ _ => Prod.ext rfl (Subsingleton.elim ..)
  let les := F.relLES (whisk Z (far 0)) d
  intro x
  refine (les.right rfl x).mp <| (tail_bijective G Z 0 _ _).injective ?_
  rw [map_zero, ← eq, F.push_comp, AddMonoidHom.comp_apply,
    (les.left rfl).apply_apply_eq_zero, map_zero]

/-- Scale first homogeneous coordinate by inverse unit. -/
def zoom (a : Z ⟶ torus) (n : ℕ) : Z ×ₚ Line n ⟶ Z ×ₚ Line n :=
  hom (fun _ x => (x.1, ⟨_, x.2.2.scale_unit (torus.atPt a x.1)⁻¹⟩)) (by
    intro R S f x
    refine Prod.ext rfl (Subtype.ext ?_)
    change Ray.scale ((torus.atPt a (Z.map f x.1))⁻¹ : Sˣ) (Ray.map f x.2.1) =
      Ray.map f (Ray.scale _ _)
    rw [torus.atPt_map, ← map_inv, Ray.map_scale]; rfl)

def inverseCoord (a : Z ⟶ torus) : Z ⟶ interval :=
  hom (fun _ x => ((torus.atPt a x)⁻¹).val)
    (fun _ _ f x => by rw [torus.atPt_map, ← map_inv]; rfl)

def zoomFar (a : Z ⟶ torus) (n : ℕ) : Z ×ₚ Far n ⟶ Z ×ₚ Far n :=
  pair (p1 _ _) (pair (p1 _ _ ≫ inverseCoord a) (p2 _ _) ≫ farScale n)

lemma zoom_sq (a : Z ⟶ torus) (n : ℕ) :
    CommSq (whisk Z (far n)) (zoomFar a n) (zoom a (n+1)) (whisk Z (far n)) := ⟨rfl⟩

/-! ## The unit calculation -/

open Matrix

/-- Polynomial extension sending (x,y) with xy=1 to diag(x,y). -/
def liftMat (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  let z := x*y - 1
  !![x*(1-z), z; -z, y]

lemma liftMat_det (x y : R) : (liftMat x y).det = 1 := by
  simp [liftMat, det_fin_two]
  ring

def liftGL (x y : R) : GL (Fin 2) R :=
  ((isUnit_iff_isUnit_det (liftMat x y)).mpr (by simp [liftMat_det])).unit

lemma map_liftGL (f : R ⟶ S) (x y) :
    GeneralLinearGroup.map f.hom (liftGL x y) = liftGL (f x) (f y) := by
  apply Units.ext
  ext i j
  change f ((liftMat x y) i j) = (liftMat (f x) (f y)) i j
  fin_cases i <;> fin_cases j <;> simp [liftMat]

lemma liftGL_one : liftGL (1:R) 1 = 1 := by
  apply Units.ext
  change liftMat _ _ = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [liftMat, one_apply]

lemma liftGL_unit (a : Rˣ) (x : Ray 2 R) :
    liftGL (a⁻¹ : Rˣ) (a:R) • x = x.scale ((a*a)⁻¹ : Rˣ) := by
  obtain ⟨v, rfl⟩ := Ray.mk_surjective x
  rw [Ray.smul_mk, Ray.scale_mk]
  symm
  refine (Ray.eq_mk_iff ..).mpr ⟨a⁻¹, ?_⟩
  change (↑a⁻¹ : R) • (liftMat _ _ *ᵥ v) = _
  funext i
  fin_cases i <;>
    simp [liftMat, dotProduct, Fin.sum_univ_two, mul_assoc, vecTail]

def pathGL (t : R) (a : Rˣ) : GL (Fin 2) R :=
  liftGL (1 - t + t * (↑a⁻¹:R)) (1 - t + t * (a:R))

lemma map_pathGL (f : R ⟶ S) (t a) :
    GeneralLinearGroup.map f.hom (pathGL t a) =
      pathGL (f t) (Units.map f.hom.toMonoidHom a) := by
  rw [pathGL, pathGL, map_liftGL, ← map_inv]
  simp only [map_add, map_mul, map_sub, map_one]
  rfl

def zoomPath (a : Z ⟶ torus) :
    interval ×ₚ Z ×ₚ Line 1 ⟶ Z ×ₚ Line 1 :=
  hom (fun _ x => (x.2.1, ⟨_, x.2.2.2.smul (pathGL x.1 (torus.atPt a x.2.1))⟩)) (by
    intro R S f x
    refine Prod.ext rfl (Subtype.ext ?_)
    change pathGL (f x.1) (torus.atPt a (Z.map f x.2.1)) • Ray.map f x.2.2.1 =
      Ray.map f (_ • _)
    rw [Ray.map_smul, map_pathGL, torus.atPt_map])

lemma zoomPath_0 (a : Z ⟶ torus) :
    endpoint 0 _ ≫ zoomPath a = 𝟙 _ := by
  refine Space.ext fun R x => Prod.ext rfl (Subtype.ext ?_)
  change pathGL ((0:ℤ) : R) (torus.atPt a x.1) • x.2.1 = x.2.1
  simp [pathGL, liftGL_one]

lemma zoomPath_1 (a : Z ⟶ torus) :
    endpoint 1 _ ≫ zoomPath a = zoom (torus.mul a a) 1 := by
  refine Space.ext fun R x => Prod.ext rfl (Subtype.ext ?_)
  let u := torus.atPt a x.1
  change pathGL ((1:ℤ) : R) u • x.2.1 = x.2.1.scale ((u*u)⁻¹ : Rˣ)
  rw [Int.cast_one, pathGL, sub_self, one_mul, one_mul, zero_add, zero_add, liftGL_unit]

def dilate (a : Z ⟶ torus) (n : ℕ) : Z ×ₚ Chart n ⟶ Z ×ₚ Chart n :=
  hom (fun R x => (x.1, fun i => (torus.atPt a x.1 : R) * x.2 i)) (by
    intro R S f x
    refine Prod.ext rfl (funext fun i => ?_)
    change (torus.atPt a (Z.map f x.1) : S) * f (x.2 i) = f (_ * x.2 i)
    rw [torus.atPt_map, map_mul]; rfl)

def dilate' (a : Z ⟶ torus) (n : ℕ) : Z ×ₚ Punctured n ⟶ Z ×ₚ Punctured n :=
  hom (fun R x => (x.1, ⟨(torus.atPt a x.1 : R) • x.2.1,
    by rw [Ray.mk_smul]; exact x.2.2⟩))
    (fun R S f x => Prod.ext rfl (Subtype.ext
      (congrArg Prod.snd ((dilate a (n+1)).naturality_apply f ((x.1, x.2.1) : (Z ×ₚ Chart (n+1)).obj R)) :)))

lemma dilate_sq (a : Z ⟶ torus) (n : ℕ) :
    CommSq (whisk Z (punct n)) (dilate' a n) (dilate a (n+1)) (whisk Z (punct n)) := ⟨rfl⟩

lemma zoom_dilate (u : Rˣ) (v : Fin n → R) :
    Ray.scale ((u⁻¹:Rˣ) : R) (Ray.chart v) = Ray.chart ((u:R) • v) := by
  rw [Ray.scale_chart, inv_inv]

lemma zoom_dilate_comm (F : RingProbe) (a : Z ⟶ torus) (n : ℕ) (d i) (x) :
    F.rel (zoom_sq a n) d i (F.rel (chart_sq Z n) d i x) =
      F.rel (chart_sq Z n) d i (F.rel (dilate_sq a n) d i x) := by
  rw [F.rel_rel, F.rel_rel]
  refine DFunLike.congr_fun (F.rel_congr ?_ ?_) x
  · exact Space.ext fun _ y => Prod.ext rfl (Subtype.ext (zoom_dilate _ y.2.1))
  · exact Space.ext fun _ y => Prod.ext rfl (Subtype.ext (zoom_dilate _ y.2))

lemma fixed_dilate (G : Geometric F) (b : Z ⟶ torus) (d i)
    (x : F.M (Z ×ₚ Punctured 0) d i)
    (hx : F.push (whisk Z (punct 0)) d i x = 0) :
    F.push (dilate' (torus.mul b b) 0) d i x = x := by
  obtain ⟨y, rfl⟩ := ((F.relLES _ _).left (sub_add_cancel i 1) x).mp hx
  rw [← F.boundary_nat (dilate_sq _ _)]
  apply congrArg (F.boundary _ _ _)
  apply (G.excise _ (chart_cut Z 0) _ _).injective
  rw [← zoom_dilate_comm]
  obtain ⟨z, hz⟩ := toRel_far_surjective G Z _ _ (F.rel (chart_sq Z 0) _ _ y)
  rw [← hz, ← F.toRel_nat, ← G.combine _ _ _ (zoomPath_0 b) (zoomPath_1 b), F.push_id]
  rfl

def symbol (u : Z ⟶ torus) : Z ⟶ Z ×ₚ Punctured 0 :=
  hom (fun R x => (x, ⟨fun _ => torus.atPt u x,
    Ray.good_of_unit 0 (torus.atPt u x).isUnit⟩)) (by
      intro R S f x
      exact Prod.ext rfl (Subtype.ext (funext fun _ => congrArg Units.val (torus.atPt_map u f x))))

def decode : Punctured 0 ⟶ torus :=
  hom (fun _ x => ((Ray.good_one _).mp x.2).unit)
    (fun _ _ _ _ => Units.ext rfl)

lemma decode_symbol (u : Z ⟶ torus) :
    symbol u ≫ whisk Z decode = pair (𝟙 _) u :=
  Space.ext fun _ _ => Prod.ext rfl (Units.ext rfl)

lemma symbol_kernel (G : Geometric F) (u v : Z ⟶ torus) (d i) (x : F.M Z d i) :
    F.push (whisk Z (punct 0)) d i (F.push (symbol u) d i x - F.push (symbol v) d i x) = 0 := by
  let h : interval ×ₚ Z ⟶ Z ×ₚ Chart 1 :=
    hom (fun R y => (y.2, fun _ =>
      (1 - (@id R y.1)) * (torus.atPt u y.2 : R) + (@id R y.1) * (torus.atPt v y.2 : R))) (by
        intro R S f y
        refine Prod.ext rfl (funext fun _ => ?_)
        change (1 - f y.1) * (torus.atPt u (Z.map f y.2) : S) +
          f y.1 * (torus.atPt v (Z.map f y.2) : S) = f (_ + _)
        rw [torus.atPt_map, torus.atPt_map, map_add, map_mul, map_mul, map_sub, map_one]; rfl)
  rw [map_sub, F.push_push, F.push_push, sub_eq_zero]
  refine DFunLike.congr_fun (G.combine _ _ h ?_ ?_ d i) x
  · refine Space.ext fun R y => Prod.ext rfl (funext fun _ => ?_)
    change (1 - ((0:ℤ) : R)) * (torus.atPt u y : R) +
      ((0:ℤ) : R) * _ = torus.atPt u y
    simp
  · refine Space.ext fun R y => Prod.ext rfl (funext fun _ => ?_)
    change (1 - ((1:ℤ) : R)) * _ +
      ((1:ℤ) : R) * (torus.atPt v y : R) = torus.atPt v y
    simp

lemma symbol_dilate (u a : Z ⟶ torus) : symbol u ≫ dilate' a 0 = symbol (torus.mul a u) :=
  rfl

lemma symbol_square (G : Geometric F) (b u : Z ⟶ torus) (d i) (x : F.M Z d i) :
    let a := torus.mul b b
    F.push (pair (𝟙 _) (torus.mul a u)) d i x - F.push (pair (𝟙 _) a) d i x =
    F.push (pair (𝟙 _) u) d i x - F.push (pair (𝟙 _) (torus.one Z)) d i x := by
  intro a
  have e := fixed_dilate G b _ _ _ (symbol_kernel G u (torus.one Z) _ _ x)
  have mul1 : torus.mul a (torus.one Z) = a :=
    Space.ext fun _ y => mul_one (torus.atPt a y)
  rw [map_sub, F.push_push, F.push_push, symbol_dilate, symbol_dilate, mul1] at e
  simpa only [map_sub, F.push_push, decode_symbol] using
    congrArg (F.push (whisk Z decode) d i) e

end Lines

namespace Geometric

variable (G : Geometric F)
include G

lemma act_mul_sub (H : Z ×ₚ torus ⟶ Y) (a b : Z ⟶ torus) (d i) (x : F.M Z d i) :
    F.push (pair (𝟙 _) (torus.mul a b) ≫ H) d i x - F.push (pair (𝟙 _) a ≫ H) d i x =
    F.push (pair (𝟙 _) b ≫ H) d i x - F.push (pair (𝟙 _) (torus.one Z) ≫ H) d i x := by
  obtain ⟨W, p, c, hc, hp⟩ := G.root a d i
  obtain ⟨x, rfl⟩ := hp x
  have h := symbol_square G c (p ≫ b) d i x
  dsimp only at h
  rw [hc] at h
  let f := pair (p1 W torus ≫ p) (p2 _ _) ≫ H
  replace h := congrArg (F.push f d i) h
  simp only [map_sub, F.push_push] at h
  rw [F.push_push, F.push_push, F.push_push, F.push_push]
  exact h

lemma act_mul (H : Z ×ₚ torus ⟶ Y) (a b : Z ⟶ torus) (d i) :
    F.push (pair (𝟙 _) (torus.mul a b) ≫ H) d i =
    F.push (pair (𝟙 _) a ≫ H) d i + F.push (pair (𝟙 _) b ≫ H) d i -
    F.push (pair (𝟙 _) (torus.one Z) ≫ H) d i := by
  ext x
  rw [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, add_sub_assoc, ← G.act_mul_sub,
    add_sub_cancel]

lemma torus_mul (a b : Z ⟶ torus) (d i) :
    F.push (torus.mul a b) d i = F.push a d i + F.push b d i - F.push (torus.one Z) d i :=
  G.act_mul (p2 _ _) a b d i

lemma act_neg (H : Z ×ₚ torus ⟶ Y) (d i) :
    F.push (pair (𝟙 _) (torus.negOne Z) ≫ H) d i =
    F.push (pair (𝟙 _) (torus.one Z) ≫ H) d i := by
  have e := G.act_mul H (torus.negOne Z) (torus.negOne Z) d i
  have mul : torus.mul (torus.negOne Z) (torus.negOne Z) = torus.one Z :=
    Space.ext fun R _ => by change (-1 : Rˣ) * -1 = 1; simp
  rw [mul, eq_sub_iff_add_eq] at e
  apply smul_right_injective _ (two_ne_zero (α := ℚ))
  dsimp only
  rw [two_smul ℚ, two_smul ℚ, e]

/-- Polarization. In particular on the summand reduced in both
torus slots, swapping them acts by minus one. -/
lemma anti (H : Z ×ₚ torus ×ₚ torus ⟶ Y) (a b : Z ⟶ torus) (d i) (x : F.M Z d i) :
    let v (c e : Z ⟶ torus) := F.push (pair (𝟙 _) (pair c e) ≫ H) d i x
    let r := torus.one Z
    v r r = 0 → v a r = 0 → v b r = 0 → v r a = 0 → v r b = 0 →
      v b a = - v a b := by
  intro v r rr ar br ra rb
  let c := torus.mul a b
  have diag : v c c = v a a + v b b - v r r :=
    DFunLike.congr_fun (G.act_mul
      (pair (p1 _ _) (pair (p2 _ _) (p2 _ _)) ≫ H) a b d i) x
  have left : v c c = v a c + v b c - v r c :=
    DFunLike.congr_fun (G.act_mul
      (pair (p1 _ _) (pair (p2 _ _) (p1 _ _ ≫ c)) ≫ H) a b d i) x
  have right e : v e c = v e a + v e b - v e r :=
    DFunLike.congr_fun (G.act_mul
      (pair (p1 _ _) (pair (p1 _ _ ≫ e) (p2 _ _)) ≫ H) a b d i) x
  rw [diag, right a, right b, right r, rr, ar, br, ra, rb] at left
  simp only [sub_zero, add_zero] at left
  rw [← add_assoc, add_assoc (v a a)] at left
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa using left

end Geometric

/-! ## Diagonal detection -/

namespace Lines

lemma zoom_neg (G : Geometric F) (Z : RingSpace) (n : ℕ) (d i) :
    F.push (zoom (torus.negOne Z) n) d i = .id _ := by
  let H : (Z ×ₚ Line n) ×ₚ torus ⟶ Z ×ₚ Line n :=
    pair (p1 _ _ ≫ p1 _ _)
      (pair (p2 _ _) (p1 _ _ ≫ p2 _ _) ≫ zoom (𝟙 torus) n ≫ p2 _ _)
  have : zoom (torus.one Z) n = 𝟙 _ := by
    refine Space.ext fun R x => Prod.ext rfl (Subtype.ext ?_)
    change Ray.scale ((1:Rˣ)⁻¹ : Rˣ) x.2.1 = x.2.1
    rw [inv_one, Units.val_one, Ray.scale_one]
  rw [← F.push_id (Z ×ₚ Line n) d i, ← this]
  exact G.act_neg H d i

namespace Detection

abbrev PairSpace (n : ℕ) := Line (n+1) ×ₚ Line (n+1)

def inL (n : ℕ) : Line (n+1) ⟶ PairSpace n := pair (𝟙 _) (base _ _)

def inR (n : ℕ) : Line (n+1) ⟶ PairSpace n := pair (base _ _) (𝟙 _)

def lift {X : RingSpace} (f : X ⟶ Z ×ₚ PairSpace n)
    (h : ∀ R x, (f.app R x).2 ∈ (twinSub n).obj R) :
    X ⟶ Z ×ₚ Twin n :=
  hom (fun R x => ((f.app R x).1, ⟨_, h R x⟩))
    (fun _ _ g x => Prod.ext
      (congrArg Prod.fst (f.naturality_apply g x) :)
      (Subtype.ext (congrArg Prod.snd (f.naturality_apply g x) :)))

lemma inL_sq (Z : RingSpace) (n : ℕ) :
    CommSq (whisk Z (far n))
      (lift (whisk Z (far n) ≫ whisk Z (inL n)) (fun _ x => (far_sep x.2).symm))
      (whisk Z (inL n)) (whisk Z (twin n)) := ⟨rfl⟩

lemma inR_sq (Z : RingSpace) (n : ℕ) :
    CommSq (whisk Z (far n))
      (lift (whisk Z (far n) ≫ whisk Z (inR n)) (fun _ x => far_sep x.2))
      (whisk Z (inR n)) (whisk Z (twin n)) := ⟨rfl⟩

def blend (Z : RingSpace) (n : ℕ) :
    interval ×ₚ Z ×ₚ Chart (n+1) ⟶ Z ×ₚ PairSpace n :=
  hom (fun R x =>
    let t : R := x.1
    let v : Fin (n+1) → R := x.2.2
    (x.2.1, ⟨_, Ray.chart_good ((1-t) • v)⟩, ⟨_, Ray.chart_good (-t • v)⟩)) (by
      intro R S f x
      let t : R := x.1
      let v : Fin (n+1) → R := x.2.2
      refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · change Ray.chart ((1 - f t) • (f ∘ v)) = Ray.map f (Ray.chart ((1-t) • v))
        rw [Ray.map_chart]
        congr 1
        funext; simp
      · change Ray.chart (-f t • (f ∘ v)) = Ray.map f (Ray.chart (-t • v))
        rw [Ray.map_chart]
        congr 1
        funext; simp)

lemma blend_sq (Z : RingSpace) (n : ℕ) :
    let j := whisk interval (whisk Z (punct n))
    CommSq j (lift (j ≫ blend Z n) (by
      intro R x
      let t : R := x.1
      apply Ray.sep_chart
      change (Ray.mk ((1-t) • x.2.2.1 - -t • x.2.2.1)).Good
      rw [← sub_smul, sub_neg_eq_add, sub_add_cancel, one_smul]
      exact x.2.2.2))
      (blend Z n) (whisk Z (twin n)) := ⟨rfl⟩

lemma blend_zero (Z : RingSpace) (n : ℕ) :
    endpoint 0 _ ≫ blend Z n = whisk Z (chart (n+1)) ≫ whisk Z (inL n) := by
  refine Space.ext fun R x => Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · let v : Fin (n+1) → R := x.2
    change Ray.chart ((1 - ((0:ℤ):R)) • v) = Ray.chart v
    simp
  · let v : Fin (n+1) → R := x.2
    change Ray.chart (-((0:ℤ):R) • v) = Ray.axis _ _
    simp [Ray.chart_zero]

lemma blend_one (Z : RingSpace) (n : ℕ) :
    endpoint 1 _ ≫ blend Z n = whisk Z (chart (n+1)) ≫
      zoom (torus.negOne Z) (n+1) ≫ whisk Z (inR n) := by
  refine Space.ext fun R x => Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · let v : Fin (n+1) → R := x.2
    change Ray.chart ((1 - ((1:ℤ):R)) • v) = Ray.axis _ _
    simp [Ray.chart_zero]
  · let v : Fin (n+1) → R := x.2
    change Ray.chart (-((1:ℤ):R) • v) =
      Ray.scale ((-1:Rˣ)⁻¹ : Rˣ) (Ray.chart v)
    rw [zoom_dilate, Int.cast_one]
    rfl

lemma twin_congr {j : X' ⟶ X} {a a' : X' ⟶ Z ×ₚ Twin n} {b b' : X ⟶ Z ×ₚ PairSpace n}
    {s : CommSq j a b (whisk Z (twin n))} {t : CommSq j a' b' (whisk Z (twin n))}
    {d i} (h : b = b') (x) : F.rel s d i x = F.rel t d i x := by
  refine DFunLike.congr_fun (F.rel_congr ?_ h) x
  have ha : a ≫ whisk Z (twin n) = a' ≫ whisk Z (twin n) := by rw [← s.w, ← t.w, h]
  exact Space.ext fun R z => Prod.ext
    (congrArg Prod.fst (Space.congr ha R z) :)
    (Subtype.ext (congrArg Prod.snd (Space.congr ha R z) :))

lemma compare (G : Geometric F) (Z : RingSpace) (n : ℕ) (d i)
    (x : F.Rel (whisk Z (far n)) d i) :
    F.rel (inL_sq Z n) d i x =
      F.rel ((zoom_sq (torus.negOne Z) n).vert_comp (inR_sq Z n)) d i x := by
  obtain ⟨x, rfl⟩ := (G.excise _ (chart_cut Z n) d i).surjective x
  rw [F.rel_rel, F.rel_rel]
  let y (j : ℤ) :=
    F.rel ((endpoint_sq j _).vert_comp (blend_sq Z n)) d i x
  calc
    _ = y 0 := twin_congr (blend_zero Z n).symm x
    _ = y 1 := by
      unfold y
      rw [← F.rel_rel (endpoint_sq 0 _) (blend_sq Z n),
        ← F.rel_rel (endpoint_sq 1 _) (blend_sq Z n), G.pair_endpoint]
    _ = _ := twin_congr (blend_one Z n) x

lemma difference (G : Geometric F) (Z : RingSpace) (n : ℕ) (d i)
    (x : F.M (Z ×ₚ Line (n+1)) d i) :
    F.push (whisk Z (inL n)) d i x - F.push (whisk Z (inR n)) d i x ∈
      Set.range (F.push (whisk Z (twin n)) d i) := by
  apply ((F.relLES _ _).mid i _).mp
  rw [map_sub, sub_eq_zero, F.toRel_nat (inL_sq Z n), compare G,
    ← F.toRel_nat, F.push_comp, zoom_neg G]
  rfl

/-- Thus any additive functional agreeing on the two projections
vanishes on ker(forgetting the line), assuming no 2-torsion. -/
lemma detect (G : Geometric F) (Z : RingSpace) (n : ℕ) (d i)
    (x : F.M (Z ×ₚ Line (n+1)) d i) (hx : F.push (p1 _ _) d i x = 0) :
    ∃ y : F.M (Z ×ₚ Twin n) d i, F.push (whisk Z (left n)) d i y = x ∧
      F.push (whisk Z (right n)) d i y = -x := by
  obtain ⟨y, hy⟩ := difference G Z n d i x
  let P := Line (n+1)
  have hz : F.push (p1 Z P ≫ pair (𝟙 _) (base _ (n+1))) d i x = 0 := by
    rw [← F.push_push, hx, map_zero]
  have id : F.push (𝟙 (Z ×ₚ P)) d i x = x := by simp
  refine ⟨y, ?_, ?_⟩
  · replace hy := congrArg (F.push (whisk Z (p1 P P)) d i) hy
    rw [map_sub, F.push_push, F.push_push, F.push_push] at hy
    exact hy.trans ((congrArg₂ (· - ·) id hz).trans (sub_zero _))
  · replace hy := congrArg (F.push (whisk Z (p2 P P)) d i) hy
    rw [map_sub, F.push_push, F.push_push, F.push_push] at hy
    exact hy.trans ((congrArg₂ (· - ·) hz id).trans (zero_sub _))

end Detection
end Lines
end OAI.NumberTheory.Transcendence.MixedTate.DAK
