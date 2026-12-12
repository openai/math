module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Geometric
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Descent

/-!
# Configurations: the permutation invariants

In a geometric probe, the motive of configurations of basis lines,
after permutation invariants, is just that of the point. Even after
product with an additional space.

By induction, after pinning first line via Čech. Crucial step uses
diagonal detection on pairs to upgrade "invariants fixing first line"
to full permutation invariants.
-/

@[expose] public section
noncomputable section

open CategoryTheory Equiv
open Function (Bijective Injective Surjective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
namespace Lines

open Space

variable {n : ℕ} {R S : CommRingCat.{0}} {W Z : RingSpace}

/-! ## GL action and standard point -/

abbrev Mat (n : ℕ) (R : CommRingCat.{0}) := GL (Fin n) R

abbrev mapGL (f : R ⟶ S) : Mat n R →* Mat n S :=
  Matrix.GeneralLinearGroup.map f.hom

@[implicit_reducible]
def generalLinear (n : ℕ) : RingSpace where
  obj R := Mat n R
  map f := ↾(mapGL f)
  map_id _ := rfl
  map_comp _ _ := rfl

def imageConfig (n : ℕ) : generalLinear n ⟶ Config n :=
  hom (fun _ M => ⟨Ray.rays M, Ray.frame_rays M⟩) (by intros; rfl)

def imageLine (n : ℕ) : generalLinear (n+1) ⟶ Line n :=
  imageConfig (n+1) ≫ first n

lemma imageConfig_surjective (n : ℕ) (R) : Surjective ((imageConfig n).app R) := by
  intro x
  obtain ⟨M, h⟩ := x.2
  exact ⟨M, Subtype.ext h⟩

lemma imageLine_surjective (n : ℕ) (R) : Surjective ((imageLine n).app R) := by
  intro x
  obtain ⟨M, h⟩ := x.2
  exact ⟨M, Subtype.ext h⟩

instance : SMul (Mat n R) ((Config n).obj R) where
  smul M x := ⟨_, x.2.smul M⟩

instance : MulAction (Mat n R) ((Config n).obj R) where
  one_smul x := Subtype.ext (funext fun i => one_smul _ (x.1 i))
  mul_smul M N x := Subtype.ext (funext fun i => mul_smul M N (x.1 i))

lemma config_map_smul (f : R ⟶ S) (M : Mat n R) (x : (Config n).obj R) :
    (Config n).map f (M • x) = mapGL f M • (Config n).map f x :=
  Subtype.ext (funext fun i => Ray.map_smul f M (x.1 i))

def standard (Z : RingSpace) (n : ℕ) : Z ⟶ Config n :=
  hom (fun R _ => (imageConfig n).app R (1 : Mat n R)) (fun _ S f _ =>
    congrArg ((imageConfig n).app S) (map_one (mapGL f)).symm)

/-! ## Permutations fixing slot(s) -/

def permSucc : Perm (Fin n) →* Perm (Fin (n+1)) :=
  Perm.extendDomainHom (finSuccAboveEquiv 0)

@[simp] lemma permSucc_zero (σ : Perm (Fin n)) : permSucc σ 0 = 0 :=
  Perm.extendDomain_apply_not_subtype σ (finSuccAboveEquiv 0) (not_not_intro rfl)

@[simp] lemma permSucc_succ (σ : Perm (Fin n)) (i) : permSucc σ i.succ = (σ i).succ := by
  change σ.extendDomain _ i.succ = _
  simpa only [finSuccAboveEquiv_apply, Fin.succAbove_zero] using Perm.extendDomain_apply_image σ (finSuccAboveEquiv 0) i

lemma reord_first (σ : Perm (Fin n)) :
    reord (permSucc σ) ≫ first n = first n := by
  refine Space.ext fun R x => Subtype.ext ?_
  change x.1 ((permSucc σ)⁻¹ 0) = x.1 0
  rw [← map_inv, permSucc_zero]

lemma reord_two (σ : Perm (Fin n)) :
    reord (permSucc (permSucc σ)) ≫ two n = two n := by
  refine Space.ext fun R x => Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change x.1 ((permSucc (permSucc σ))⁻¹ 0) = x.1 0
    rw [← map_inv, permSucc_zero]
  · change x.1 ((permSucc (permSucc σ))⁻¹ (Fin.succ 0)) = x.1 (Fin.succ 0)
    rw [← map_inv, permSucc_succ, ← map_inv, permSucc_zero]

/-! ## Pinning -/

/-- Remaining slots of a configuration with first slot the axis. -/
@[implicit_reducible]
def Pinned (n : ℕ) : RingSpace where
  obj R := {x : Fin n → Ray (n+1) R // Ray.Frame fun i => (x i).tail}
  map f := ↾fun x => ⟨fun i => Ray.map f (x.1 i), by
    simp_rw [← Ray.map_tail]; exact x.2.map f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ => Ray.map_id _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (funext fun _ => Ray.map_comp f g _)

def drop (n : ℕ) : Pinned n ⟶ Config n :=
  hom (fun _ x => ⟨_, x.2⟩)
    (fun _ _ f _ => Subtype.ext (funext fun _ => (Ray.map_tail f _).symm))

def insertPad (n : ℕ) : Config n ⟶ Pinned n :=
  hom (fun _ x => ⟨fun i => (x.1 i).pad, by simpa using x.2⟩)
    (fun _ _ f _ => Subtype.ext (funext fun _ => (Ray.map_pad f _).symm))

variable {F : RingProbe}

lemma drop_bijective (G : Geometric F) (W : RingSpace) (n : ℕ) (d i) :
    Bijective (F.push (whisk W (drop n)) d i) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨F.push (whisk W (insertPad n)) d i, ?_, ?_⟩
  · let h : interval ×ₚ W ×ₚ Pinned n ⟶ W ×ₚ Pinned n :=
      hom (fun R x => (x.2.1, ⟨fun j => Ray.scale x.1 (x.2.2.1 j), by simpa using x.2.2.2⟩))
        (fun _ _ f _ => Prod.ext rfl
          (Subtype.ext (funext fun _ => (Ray.map_scale f _ _).symm)))
    have h₀ : endpoint 0 _ ≫ h = whisk W (drop n) ≫ whisk W (insertPad n) := by
      refine Space.ext fun R x => Prod.ext rfl (Subtype.ext (funext fun j => ?_))
      change Ray.scale ((0:ℤ) : R) (x.2.1 j) = (x.2.1 j).tail.pad
      simp
    have h₁ : endpoint 1 _ ≫ h = 𝟙 _ := by
      refine Space.ext fun R x => Prod.ext rfl (Subtype.ext (funext fun j => ?_))
      change Ray.scale ((1:ℤ) : R) (x.2.1 j) = x.2.1 j
      simp
    intro x
    rw [F.push_push, G.combine _ _ h h₀ h₁, F.push_id]; rfl
  · have : whisk W (insertPad n) ≫ whisk W (drop n) = 𝟙 _ :=
      Space.ext fun _ _ => Prod.ext rfl (Subtype.ext (funext fun _ => Ray.tail_pad _))
    intro x
    rw [F.push_push, this, F.push_id]; rfl

namespace Pin

variable (l : W ⟶ generalLinear (n+1))

abbrev line : W ⟶ Line n := l ≫ imageLine n

abbrev matrix {R} (w : W.obj R) : Mat (n+1) R := l.app R w

lemma axis {R} (w : W.obj R) :
    matrix l w • Ray.axis n R = ((line l).app R w).1 :=
  Ray.smul_axis (matrix l w)

lemma natural (f : R ⟶ S) (w) (v : Ray (n+1) R) :
    (matrix l (W.map f w))⁻¹ • Ray.map f v =
      Ray.map f ((matrix l w)⁻¹ • v) := by
  rw [Ray.map_smul, map_inv]
  exact congrArg (fun M : Mat (n+1) S => M⁻¹ • Ray.map f v)
    (l.naturality_apply f w)

def pinned : pull (line l) (first n) ⟶ W ×ₚ Pinned n :=
  hom (fun R x => (x.1.1, ⟨fun i => (matrix l x.1.1)⁻¹ • x.1.2.1 i.succ, by
    let M := matrix l x.1.1
    have : M⁻¹ • x.1.2.1 0 = Ray.axis n R :=
      (inv_smul_eq_iff).mpr (((axis l _).trans (congrArg Subtype.val x.2)).symm)
    exact (Ray.frame_axis _ this).mp (x.1.2.2.smul _)⟩))
    (fun _ _ f _ => Prod.ext rfl (Subtype.ext (funext fun _ => natural l f _ _)))

lemma pinned_bijective (R) : Bijective ((pinned l).app R) := by
  constructor
  · rintro ⟨⟨w, x⟩, hx⟩ ⟨⟨v, y⟩, hy⟩ h
    have hw : w = v := (congrArg Prod.fst h :)
    subst v
    refine Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun i => ?_)))
    cases i using Fin.cases with
    | zero => exact congrArg Subtype.val (hx.symm.trans hy)
    | succ j =>
      exact MulAction.injective (matrix l w)⁻¹
        (congrFun (congrArg Subtype.val (congrArg Prod.snd h)) j :)
  · rintro ⟨w, x⟩
    let y := Matrix.vecCons (Ray.axis n R) x.1
    have hy : Ray.Frame y := by
      apply (Ray.frame_axis y rfl).mpr
      simpa [y] using x.2
    refine ⟨⟨(w, ⟨_, hy.smul (matrix l w)⟩), Subtype.ext (axis l w).symm⟩,
      Prod.ext rfl (Subtype.ext (funext fun i => ?_))⟩
    change (matrix l w)⁻¹ • matrix l w • y i.succ = x.1 i
    simp [y]

def smaller := pinned l ≫ whisk W (drop n)

lemma smaller_bijective (G : Geometric F) (d i) : Bijective (F.push (smaller l) d i) := by
  rw [smaller, F.push_comp]
  exact (drop_bijective G W n d i).comp (F.push_bijective _ (pinned_bijective l) _ _)

lemma smaller_reord (σ : Perm (Fin n)) :
    bc (line l) (reord (permSucc σ)) (reord_first σ) ≫ smaller l =
      smaller l ≫ whisk W (reord σ) := by
  refine Space.ext fun R x => Prod.ext rfl (Subtype.ext (funext fun i => ?_))
  change Ray.tail ((matrix l x.1.1)⁻¹ • x.1.2.1 ((permSucc σ)⁻¹ i.succ)) =
    Ray.tail ((matrix l x.1.1)⁻¹ • x.1.2.1 (σ⁻¹ i).succ)
  rw [← map_inv permSucc, permSucc_succ]

end Pin

namespace Pin

variable (l : W ⟶ generalLinear (n+2))

def farPinned : pull (line l) (left n) ⟶ W ×ₚ Far n :=
  hom (fun R x => (x.1.1, ⟨(matrix l x.1.1)⁻¹ • x.1.2.1.2.val, by
    let M := matrix l x.1.1
    have : M⁻¹ • x.1.2.1.1.val = Ray.axis (n+1) R :=
      inv_smul_eq_iff.mpr (((axis l _).trans (congrArg Subtype.val x.2)).symm)
    rw [← Ray.sep_axis, ← this]
    exact (sep x.1.2).smul _⟩))
    (fun _ _ f _ => Prod.ext rfl (Subtype.ext (natural l f _ _)))

lemma farPinned_bijective (R) : Bijective ((farPinned l).app R) := by
  constructor
  · rintro ⟨⟨w, x⟩, hx⟩ ⟨⟨v, y⟩, hy⟩ h
    have hw : w = v := (congrArg Prod.fst h :)
    subst v
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (hx.symm.trans hy) (Subtype.ext
      (MulAction.injective (matrix l w)⁻¹ (congrArg Subtype.val (congrArg Prod.snd h) :))))))
  · rintro ⟨w, x⟩
    have hy : Ray.Sep (((line l).app R w).val) (matrix l w • x.1) := by
      rw [← axis]; exact (far_sep x).smul _
    refine ⟨⟨(w, ⟨(_, ⟨_, hy.right⟩), hy⟩), rfl⟩,
      Prod.ext rfl (Subtype.ext (inv_smul_smul (matrix l w) x.1))⟩

def smaller' := farPinned l ≫ whisk W (tail n)

lemma smaller'_bijective (G : Geometric F) (d i) : Bijective (F.push (smaller' l) d i) := by
  rw [smaller', F.push_comp]
  exact (tail_bijective G W n d i).comp (F.push_bijective _ (farPinned_bijective l) _ _)

lemma smaller_two :
    bc (line l) (two n) (show two n ≫ left n = first (n+1) from rfl) ≫ smaller' l =
      smaller l ≫ whisk W (first n) := rfl

end Pin

/-! ## Detection induction -/

def FullOK (F : RingProbe) (n : ℕ) : Prop :=
  ∀ Z : RingSpace, F.Tests (p1 Z (Config n)) (fun σ => whisk Z (reord σ))

def FirstOK (F : RingProbe) (n : ℕ) : Prop :=
  ∀ Z : RingSpace, F.Tests (whisk Z (first n)) (fun σ => whisk Z (reord (permSucc σ)))

def TwoOK (F : RingProbe) (n : ℕ) : Prop :=
  ∀ Z : RingSpace, F.Tests (whisk Z (two n))
    (fun σ => whisk Z (reord (permSucc (permSucc σ))))

lemma firstOK (G : Geometric F) (h : FullOK F n) : FirstOK F n := by
  refine F.tests_descent (imageLine n) (imageLine_surjective n)
    (first n) (𝟙 _) _ rfl _ reord_first reord_first
    (fun _ _ => by rw [map_mul, reord_mul]) ?_
  intro W w l hl; subst w
  let b : pull (Pin.line l) (𝟙 _) ⟶ W := hom (fun _ x => x.1.1) (by intros; rfl)
  have hb R : Bijective (b.app R) := by
    rw [Function.bijective_iff_has_inverse]
    exact ⟨fun x => ⟨(x, (Pin.line l).app R x), rfl⟩,
      fun y => Subtype.ext (Prod.ext rfl y.2), fun _ => rfl⟩
  exact (F.tests_congr _ _ (Pin.smaller_bijective l G) (F.push_bijective b hb)
    rfl (Pin.smaller_reord l)).mpr (h W)

lemma twoOK (G : Geometric F) (h : FirstOK F n) : TwoOK F n := by
  refine F.tests_descent (imageLine (n+1)) (imageLine_surjective _)
    (first (n+1)) (left n) _ rfl _ (fun σ => reord_first (permSucc σ)) reord_two
    (fun _ _ => by rw [map_mul, map_mul, reord_mul]) ?_
  intro W w l hl; subst w
  exact (F.tests_congr _ _ (Pin.smaller_bijective l G) (Pin.smaller'_bijective l G)
    (Pin.smaller_two l) (fun σ => Pin.smaller_reord l (permSucc σ))).mpr (h W)

lemma full_of_small (F : RingProbe) (h : n ≤ 1) : FullOK F n := by
  intro Z
  apply F.tests_bijective
  intro R
  constructor
  · intro x y hxy
    refine Prod.ext hxy (Subtype.ext (funext fun i => ?_))
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      obtain rfl : n = 0 := by omega
      exact (Ray.eq_axis (x.2.2.good i)).trans (Ray.eq_axis (y.2.2.good i)).symm
  · exact fun z => ⟨(z, (standard Z n).app R z), rfl⟩

lemma full_step (G : Geometric F) (h : FirstOK F (n+1)) (k : TwoOK F n) :
    FullOK F (n+2) := by
  intro Z d i
  constructor
  · intro z
    refine ⟨F.push (pair (𝟙 Z) (standard Z _)) d i z, ?_⟩
    rw [F.push_push, pair_p1, F.push_id]; rfl
  · intro x hx
    let π := F.push (whisk Z (first (n+1))) d i
    obtain ⟨y, hl, hr⟩ := Detection.detect G Z n d i (π x)
      (by unfold π; rw [F.push_push]; exact hx)
    obtain ⟨v, rfl⟩ := (k Z d i).surj y
    let u := fun σ : Perm (Fin (n+2)) => F.push (whisk Z (reord σ)) d i
    have avg_u σ z : avg u (u σ z) = avg u z :=
      avg_right u (fun g g' => by
        have w : whisk Z (reord (g*g')) =
            whisk Z (reord g') ≫ whisk Z (reord g) := by rw [reord_mul]; rfl
        unfold u
        rw [w, F.push_comp]) _ _
    rw [F.push_push] at hl hr
    change π v = π x at hl
    let σ : Perm (Fin (n+2)) := swap 0 (Fin.succ 0)
    have w : whisk Z (reord σ) ≫ whisk Z (first _) =
        whisk Z (two n) ≫ whisk Z (right n) := by
      refine Space.ext fun R z => Prod.ext rfl (Subtype.ext ?_)
      change z.2.1 ((swap _ _)⁻¹ 0) = z.2.1 (Fin.succ 0)
      rw [swap_inv, swap_apply_left]
    rw [← w, ← F.push_push] at hr
    change π (u σ v) = - π x at hr
    have kill : π (x+x - (v-u σ v)) = 0 := by
      rw [map_sub, map_add, map_sub, hl, hr, sub_neg_eq_add, sub_self]
    have e := (h Z d i).vanish (avg u) (fun t => avg_u (permSucc t)) kill
    rw [map_sub, map_add, map_sub, avg_u, sub_self, sub_zero] at e
    exact smul_right_injective _ (two_ne_zero (α := ℚ)) (by simpa [two_smul] using e)

/-- **Configuration theorem** for geometric probes. -/
theorem config (G : Geometric F) (Z : RingSpace) (n : ℕ) :
    F.Tests (p1 Z (Config n)) (fun σ => whisk Z (reord σ)) := by
  suffices FullOK F n from this Z
  induction n using Nat.twoStepInduction with
  | zero => exact full_of_small F (by decide)
  | one => exact full_of_small F (by decide)
  | more n h k => exact full_step G (firstOK G k) (twoOK G (firstOK G h))

end Lines
end OAI.NumberTheory.Transcendence.MixedTate.DAK
