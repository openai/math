module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.NumberTheory.Langlands.UFrame.SpaceUltra

/-! # Assembling bounded badges -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open UFrame CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt Filter

variable {I : Type} {G : Ground} {A : G.Alg} [PerfectRing A G.p]

namespace Pallet
scoped instance pow_perfect : PerfectRing (PowAlg I A) G.p := by
  change PerfectRing (I → A) _
  refine ⟨⟨fun _ _ h => funext fun i =>
    (PerfectRing.bijective_frobenius (R := A) (p := G.p)).1 (congrFun h i),?_⟩⟩
  intro x
  choose y hy using fun i => (PerfectRing.bijective_frobenius (R := A) (p := G.p)).2 (x i)
  exact ⟨y,funext hy⟩

scoped instance up_perfect (U : UFrame I) : PerfectRing (U.up A) G.p := by
  change PerfectRing (U.H A) _
  refine ⟨⟨?_,?_⟩⟩
  · intro x y
    ultra with i
    exact fun h => (PerfectRing.bijective_frobenius (R := A) (p := G.p)).1 h
  · intro x
    ultra with i
    exact (PerfectRing.bijective_frobenius (R := A) (p := G.p)).2 _

scoped instance pow_zero : ZeroCast (PowAlg I A) G.p := commAlg_zeroCast _ _
scoped instance up_zero (U : UFrame I) : ZeroCast (U.up A) G.p := commAlg_zeroCast _ _

end Pallet
open scoped Pallet

private abbrev pr (i : I) : Laurent G.p (PowAlg I A) →+* Laurent G.p A :=
  Laurent.map (proj A i).hom.toRingHom

private lemma scalar_ext {x y : Laurent G.p (PowAlg I A)}
    (h : ∀ i, pr i x = pr i y) : x = y :=
  Laurent.ext_digit fun j => funext fun i => by
    have := congrArg (·.digit j) (h i)
    simp only [pr,Laurent.digit_map] at this
    exact this

private lemma scalar {d : ℤ} (x : I → Laurent G.p A)
    (h : ∀ i, (x i).Fil d) :
    ∃ u : Laurent G.p (PowAlg I A), ∀ i, pr i u = x i := by
  obtain ⟨u,hu⟩ : ∃ u : Laurent G.p (PowAlg I A), ∀ j, u.digit j = fun i => (x i).digit j :=
    Laurent.exists_digit _ ⟨d, fun j hj => funext fun i => h i j hj⟩
  exact ⟨u,fun i => Laurent.ext_digit fun j => by rw [pr,Laurent.digit_map,hu]; rfl⟩

private abbrev mpr (i : I) : MatFamily G.n G.E (Laurent G.p (PowAlg I A)) →+*
    MatFamily G.n G.E (Laurent G.p A) :=
  MatFamily.map (pr i)

private lemma matrix_ext {x y : MatFamily G.n G.E (Laurent G.p (PowAlg I A))}
    (h : ∀ i, mpr i x = mpr i y) : x = y := by
  ext e k j
  exact scalar_ext fun i => congrArg (fun x => x e k j) (h i)

private lemma matrix {d : ℤ} (x : I → MatFamily G.n G.E (Laurent G.p A))
    (h : ∀ i, (x i).Fil d) :
    ∃ u : MatFamily G.n G.E (Laurent G.p (PowAlg I A)), ∀ i, mpr i u = x i := by
  choose u hu using fun e k j => scalar (fun i => x i e k j) (fun i => h i e k j)
  refine ⟨fun e => Matrix.of (u e), fun i => ?_⟩
  ext e k j
  exact hu e k j i

lemma rat_pow_ext {x y : G.RatGauge (PowAlg I A)}
    (h : ∀ i, G.ratMap (proj A i) x = G.ratMap (proj A i) y) : x = y :=
  Gauge.matrix_injective (matrix_ext fun i => congrArg Gauge.matrix (h i))

lemma rat_pow {d : ℤ} (x : I → G.RatGauge A) (h : ∀ i, (x i).Bounded d) :
    ∃ u : G.RatGauge (PowAlg I A), ∀ i, G.ratMap (proj A i) u = x i := by
  obtain ⟨u,hu⟩ := matrix (fun i => Gauge.matrix (x i)) (fun i => (h i).1)
  obtain ⟨v,hv⟩ := matrix (fun i => Gauge.matrix (x i)⁻¹) (fun i => (h i).2)
  have h₁ : u * v = 1 := matrix_ext fun i => by
    rw [map_mul,hu,hv,← map_mul,mul_inv_cancel,map_one,map_one]
  have h₂ : v * u = 1 := matrix_ext fun i => by
    rw [map_mul,hv,hu,← map_mul,inv_mul_cancel,map_one,map_one]
  exact ⟨Gauge.ofMatrix u v h₁ h₂, fun i => Gauge.matrix_injective (hu i)⟩

attribute [local instance] externalAlg

private lemma scalar_fil (U : UFrame I) (x : Laurent G.p (PowAlg I A))
    (h : Laurent.map (U.ult A).hom.toRingHom x = 0) (d : ℤ) :
    ∀ᶠ i in U.f, (pr i x).Fil d := by
  have e (j) : ∀ᶠ i in U.f, x.digit j i = 0 := by
    apply U.cls_eq.mp
    exact ((Laurent.digit_map (U.ult A).hom.toRingHom x j).symm.trans
      (by rw [h, Laurent.digit_zero]; rfl))
  obtain ⟨a,ha⟩ := x.exists_fil
  filter_upwards [(Set.finite_Ico a d).eventually_all.mpr fun j _ => e j] with i ei j hj
  rw [pr,Laurent.digit_map]
  rcases lt_or_ge j a with h'|h'
  · rw [ha j h', map_zero]
  exact ei j ⟨h',hj⟩

lemma rat_ult_fil (U : UFrame I) {x y : G.RatGauge (PowAlg I A)}
    (h : G.ratMap (U.ult A) x = G.ratMap (U.ult A) y) (d : ℤ) :
    ∀ᶠ i in U.f,
      (Gauge.matrix (G.ratMap (proj A i) x) - Gauge.matrix (G.ratMap (proj A i) y)).Fil d := by
  refine eventually_all.mpr fun e => eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
  refine (scalar_fil U (Gauge.matrix x e k j - Gauge.matrix y e k j) ?_ d).mono ?_
  · rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun z => Gauge.matrix z e k j) h)
  intro i hi
  rw [map_sub] at hi
  exact hi

lemma pow_badge {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]
    (x : S.atlas ⊤ (PowAlg I A))
    (b : I → Badge S A) (hx : ∀ i, (S.atlas ⊤).map (proj A i) x = (b i).data)
    {d : ℤ} (h : ∀ i j, ((b i).g j).Bounded d) :
    ∃ u : Badge S (PowAlg I A), u.data = x ∧ ∀ i, u.map (proj A i) = b i := by
  choose g hg using fun j => rat_pow (fun i => (b i).g j) (fun i => h i j)
  have mark (j) : S.Mark x j (g j) :=
    rat_pow_ext fun i => by
      rw [map_mul,Ground.ratMap_F,Shape.map_trip,hx,hg]
      exact (b i).mark j
  exact ⟨⟨_,_,mark⟩,rfl,fun i => Badge.ext (hx i) (funext fun j => hg j i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
