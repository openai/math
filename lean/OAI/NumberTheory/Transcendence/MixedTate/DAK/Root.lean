module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Near
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.Ring

/-!
# Surjectivity on motives after adjoining a square root of a unit

via involution and étale-local verification.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Space

namespace Root

variable {R S : CommRingCat.{0}} {Ω : Type} [Field Ω] [CharZero Ω]

open Polynomial in
def algebra (a : Rˣ) : StandardEtalePair R where
  f := X ^ 2 - C a.val
  monic_f := monic_X_pow_sub_C _ (by decide)
  g := 2 * X
  cond := ⟨1,0,1, by simp [one_add_one_eq_two, map_ofNat]⟩

abbrev uMap (f : R ⟶ S) : Rˣ →* Sˣ := Units.map f.hom.toMonoidHom

open Polynomial in
lemma exists_near [IsAlgClosed Ω] (v : R →+* Ω) (a : Rˣ) :
    Near v (fun S f => ∃ b : Sˣ, b * b = uMap f a) := by
  let A := algebra a
  refine ⟨.of A.Ring, CommRingCat.ofHom (algebraMap _ A.Ring),
    RingHom.etale_algebraMap.mpr inferInstance, ?_, ?_⟩
  · let := v.toAlgebra
    have hu : IsUnit (algebraMap (↑R) Ω a) := a.isUnit.map _
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((algebraMap (↑R) Ω) a) (n := 2) (by decide)
    have ne : x ≠ 0 := fun h => hu.ne_zero (by rw [← hx, h]; simp)
    have w : A.HasMap x := by
      constructor
      · simp [A, algebra, hx]
      · simp [A, algebra, ne, isUnit_iff_ne_zero, map_ofNat]
    exact ⟨(A.lift x w).toRingHom, RingHom.ext fun r => (A.lift x w).commutes r⟩
  · have e : A.X * A.X = algebraMap (↑R) A.Ring a := by
      have := A.hasMap_X.1
      rwa [show A.f = X ^ 2 - C a.val from rfl, map_sub, map_pow, aeval_X, aeval_C,
        pow_two, sub_eq_zero] at this
    have hp : IsUnit (A.X * A.X) := e ▸ a.isUnit.map _
    have u : IsUnit A.X := isUnit_of_mul_isUnit_left hp
    exact ⟨u.unit, Units.ext e⟩

lemma unique_near (v : R →+* Ω) (a b : Rˣ) (h : a * a = b * b) :
    Near v (fun _ f => uMap f a = uMap f b ∨ uMap f a = -uMap f b) := by
  have hsub : (a.val + b.val) * (a.val - b.val) = 0 := by
    rw [← sq_sub_sq, pow_two, pow_two, sub_eq_zero]
    exact congrArg Units.val h
  by_cases hv : v (a.val - b.val) = 0
  · have nn : v (a.val + b.val) ≠ 0 := by
      rw [map_sub, sub_eq_zero] at hv
      rw [map_add, hv, ← two_mul]
      exact mul_ne_zero (by norm_num) (b.isUnit.map v).ne_zero
    refine (Near.unit _ nn).mono fun S f u => Or.inl (Units.ext ?_)
    have : f.hom (a.val - b.val) = 0 :=
      u.mul_right_inj.mp (by change f.hom _ * _ = _; rw [← map_mul, hsub, map_zero, mul_zero])
    rw [map_sub, sub_eq_zero] at this
    exact this
  · refine (Near.unit _ hv).mono fun S f u => Or.inr (Units.ext ?_)
    have : f.hom (a.val + b.val) = 0 :=
      u.mul_left_inj.mp (by change _ * f.hom _ = _; rw [← map_mul, hsub, map_zero, zero_mul])
    rw [map_add, ← eq_neg_iff_add_eq_zero] at this
    exact this

variable {X : RingSpace}

@[implicit_reducible]
def modSpace (m : X ⟶ X) : RingSpace where
  obj R := Quot (fun x y => m.app R x = y)
  map f := ↾(Quot.lift (fun x => Quot.mk _ (X.map f x))
    (fun _ _ h => Quot.sound (by rw [m.naturality_apply, h])))
  map_id R := ConcreteCategory.hom_ext _ _ (Quot.ind
    (fun y => by change Quot.mk _ (X.map (𝟙 R) y) = _; rw [X.map_id]; rfl))
  map_comp f g := ConcreteCategory.hom_ext _ _ (Quot.ind
    (fun y => by change Quot.mk _ (X.map (f ≫ g) y) = _; rw [X.map_comp]; rfl))

def quo (m : X ⟶ X) : X ⟶ modSpace m :=
  hom (fun _ => Quot.mk _) (by intros; rfl)

lemma quo_eq (m : X ⟶ X) (x : X.obj R) : (quo m).app R (m.app R x) = (quo m).app R x := by
  symm
  exact Quot.sound rfl

lemma quo_surj (F : RingProbe) (m : X ⟶ X) (hm : m ≫ m = 𝟙 _) (n i) :
    Function.Surjective (F.push (quo m) n i) := by
  let d : ∀ R, (modSpace m).obj R → ((qfree X n).obj R).E n := fun R => Quot.lift
    (fun x => qfree.gen X n x + qfree.gen X n (m.app R x)) (by
      rintro x _ rfl
      have : m.app R (m.app R x) = x := Space.congr hm R x
      rw [this, add_comm])
  have de (R x) : d R ((quo m).app R x) =
      qfree.gen X n x + qfree.gen X n (m.app R x) := rfl
  have q (R) : Function.Surjective ((quo m).app R) := Quot.exists_rep
  let c := qfree.desc d (fun _ _ => qfree.cycle _) (by
    intro R S f x
    obtain ⟨x,rfl⟩ := q R x
    rw [← (quo m).naturality_apply, de, de, map_add, qfree.gen_nat, qfree.gen_nat,
      m.naturality_apply])
  have p : c ≫ qfree.map (quo m) n = 𝟙 _ + 𝟙 _ := by
    refine qfree.ext fun R x => ?_
    obtain ⟨x,rfl⟩ := q R x
    unfold c
    rw [NatTrans.comp_app,Cx.comp_f, AddMonoidHom.comp_apply, qfree.desc_gen, de, map_add,
      qfree.map_gen, qfree.map_gen, quo_eq]
    rfl
  intro x
  refine ⟨F.map c i ((2:ℚ)⁻¹ • x), ?_⟩
  rw [Probe.push, ← Probe.map_comp_apply, p, Probe.map_add, Probe.map_id,
    AddMonoidHom.add_apply, AddMonoidHom.id_apply, ← two_smul ℚ,
    smul_inv_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

variable (a : X ⟶ torus)

@[ext]
structure Point (R) where
  base : X.obj R
  val : Rˣ
  sq : val * val = torus.atPt a base

@[implicit_reducible]
def cover : RingSpace where
  obj := Point a
  map f := ↾fun x => ⟨X.map f x.base, uMap f x.val,
    by rw [← map_mul, x.sq, torus.atPt_map]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by
    refine Point.ext ?_ ?_
    · change X.map _ _ = x.base; simp
    · rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    refine Point.ext ?_ ?_
    · change X.map _ _ = _
      rw [X.map_comp]; rfl
    · rfl

def flip : cover a ⟶ cover a :=
  hom (fun _ x => ⟨x.base,-x.val,by rw [← x.sq]; exact Units.ext (neg_mul_neg _ _)⟩)
    (fun _ _ f x => by
      refine Point.ext ?_ ?_
      · rfl
      · exact Units.ext (map_neg f.hom x.val.val).symm)

abbrev target := modSpace (flip a)
abbrev forgetSign := quo (flip a)

def forgetRoot : target a ⟶ X :=
  hom (fun _ => Quot.lift Point.base (by rintro _ _ rfl; rfl)) (fun _ _ _ => Quot.ind (by intros; rfl))

lemma forget_et (n) : EtIso (qfree.map (forgetRoot a) n) := by
  apply qfree.etIso
  · intro R Ω _ _ _ v x y h
    obtain ⟨x,rfl⟩ := (show Function.Surjective ((forgetSign a).app R) from Quot.exists_rep) x
    obtain ⟨y,rfl⟩ := (show Function.Surjective ((forgetSign a).app R) from Quot.exists_rep) y
    change x.base = y.base at h
    refine (unique_near v x.val y.val (by rw [x.sq, y.sq, h])).mono ?_
    intro S f e
    rw [← (forgetSign a).naturality_apply, ← (forgetSign a).naturality_apply]
    rcases e with e|e
    · exact congrArg _ (Point.ext (congrArg (X.map f) h) e)
    · have E : (cover a).map f x = (flip a).app S ((cover a).map f y) :=
        Point.ext (congrArg (X.map f) h) e
      rw [E, forgetSign, quo_eq]
  · intro R Ω _ _ _ v x
    refine (exists_near v (torus.atPt a x)).mono ?_
    rintro S f ⟨b,h⟩
    exact ⟨(forgetSign a).app S ⟨X.map f x, b, h.trans (torus.atPt_map a f x).symm⟩, rfl⟩

lemma surj {F : RingProbe} (c : EtProbe F) (n i) :
    Function.Surjective (F.push (forgetSign a ≫ forgetRoot a) n i) := by
  have h : flip a ≫ flip a = 𝟙 _ :=
    Space.ext fun _ x => by
      refine Point.ext ?_ ?_
      · rfl
      · exact neg_neg x.val
  rw [F.push_comp]
  exact (c.weq (forget_et a n) i).surjective.comp (quo_surj F _ h n i)

end Root

theorem EtProbe.geometric {F : RingProbe} (c : EtProbe F)
    (homotopy : ∀ (X : RingSpace) (n i), Function.Bijective (F.push (p2 interval X) n i)) :
    Geometric F where
  homotopy := homotopy
  root a n i :=
    ⟨Root.cover a, Root.forgetSign a ≫ Root.forgetRoot a,
      hom (fun _ x => x.val) (by intros; rfl), Space.ext (fun _ x => x.sq), Root.surj a c n i⟩
  excise s h n i := c.weq (qrel.etIso s h n) i

end OAI.NumberTheory.Transcendence.MixedTate.DAK
