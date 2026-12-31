module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Plan
public import OAI.NumberTheory.Langlands.LatticeModifications.DM
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Classify
import OAI.NumberTheory.Langlands.UFrame.Ring
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Order.Filter.Ultrafilter.Defs

/-! # Uniform normalization bound by ultraproduct -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt Gauge Filter

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} [Fintype E]
    {σ : Equiv.Perm E}

public section

variable (σ) in
/-- Normalization with a common bound for change of basis and depth parameters. -/
@[expose] def Bound {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    (C : Gauge n E (Laurent p k)) (D : ℤ) : Prop :=
  ∃ H M, Normal σ C H M ∧ H.Bounded D ∧ Nonempty (Plan σ M D) ∧
    (slopes σ M = 0 → M = 1)

lemma Plan.mono {M : Model n E} {d D : ℤ}
    (P : Plan σ M d) (h : d ≤ D) : Nonempty (Plan σ M D) :=
  ⟨P.d, P.good, fun _ => (neg_le_neg h).trans (P.lower _),
    fun _ => (P.upper _).trans h, P.nonneg.trans h⟩

end

namespace Ultra
variable {I : Type} (K : I → Type) [∀ i, Field (K i)]

abbrev ProdRing := ∀ i, K i
local notation "R" => ProdRing K

abbrev pr (i : I) : R →+* K i := Pi.evalRingHom _ i

lemma ultra_exists (U : Ultrafilter I) :
    ∃ (k : Type) (_ : Field k) (q : R →+* k),
      Function.Surjective q ∧ ∀ x, q x = 0 → ∀ᶠ i in U, x i = 0 := by
  let u : UFrame I := ⟨U⟩
  let q : R →+* u.Germ K :=
    { toFun := u.cls
      map_one' := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
  exact ⟨_,_,q,u.cls_surjective,fun _ h => u.cls_eq.mp h⟩

open Polynomial in
-- As in VClosed.field_quotient
lemma algClosed [∀ i, IsAlgClosed (K i)] {k : Type} [Field k]
    (q : R →+* k) (hq : Function.Surjective q) : IsAlgClosed k := by
  apply IsAlgClosed.of_exists_root
  intro f hm hd
  obtain ⟨g,rfl,he,hg⟩ := lifts_and_degree_eq_and_monic
    (f := q) (map_surjective q hq f) hm
  choose x hx using fun i => IsAlgClosed.exists_root (g.map (pr K i)) (by
    rw [hg.degree_map, he]; exact hd.degree_pos.ne')
  have h : g.eval x = 0 := by
    funext i
    rw [show g.eval x i = pr K i (g.eval x) from rfl, ← eval_map_apply]
    exact hx i
  exact ⟨q x, by rw [eval_map_apply,h,map_zero]⟩

variable [∀ i, CharP (K i) p] [∀ i, IsAlgClosed (K i)]

local instance : ZeroCast (∀ i, K i) p :=
  ⟨funext fun _ => by simp [CharP.cast_eq_zero]⟩

local instance : PerfectRing (∀ i, K i) p := by
  constructor
  change Function.Bijective (fun x : R => x ^ p)
  have h i : Function.Bijective (fun x : K i => x ^ p) := PerfectRing.bijective_frobenius
  constructor
  · intro x y he
    exact funext fun i => (h i).1 (congrFun he i)
  · intro x
    choose y hy using fun i => (h i).2 (x i)
    exact ⟨y, funext hy⟩

abbrev π (i : I) : Laurent p (ProdRing K) →+* Laurent p (K i) :=
  Laurent.map (pr K i)

lemma sep {x y : Laurent p (ProdRing K)} (h : ∀ i, π K i x = π K i y) : x = y := by
  apply Laurent.ext_digit
  intro j
  funext i
  simpa [π] using congrArg (·.digit j) (h i)

lemma gather (x : ∀ i, Laurent p (K i)) (b : ℤ) (h : ∀ i, (x i).Fil b) :
    ∃ y, ∀ i, π K i y = x i := by
  obtain ⟨y,hy⟩ := Laurent.exists_digit (p := p) (fun j i => (x i).digit j)
    ⟨b, fun j hj => funext fun i => h i j hj⟩
  exact ⟨y,fun i => Laurent.ext_digit fun _ => by simp [π,hy]⟩

section
omit [Fintype E]

lemma sepMat {X Y : MatFamily n E (Laurent p R)}
    (h : ∀ i, MatFamily.map (π K i) X = MatFamily.map (π K i) Y) : X = Y :=
  funext fun e => Matrix.ext fun j k => sep K fun i => congrArg (fun Z => Z e j k) (h i)

lemma gatherMat (X : ∀ i, MatFamily n E (Laurent p (K i)))
    (b : ℤ) (h : ∀ i, MatFamily.Fil (X i) b) :
    ∃ Y, ∀ i, MatFamily.map (π K i) Y = X i := by
  choose y hy using fun e j k => gather K (fun i => X i e j k) b (fun i => h i e j k)
  exact ⟨fun e => Matrix.of (y e), fun _ => funext fun _ => Matrix.ext fun _ _ => hy ..⟩

lemma gatherGauge (C : ∀ i, Gauge n E (Laurent p (K i)))
    (b : ℤ) (h : ∀ i, Bounded (C i) b) :
    ∃ A, ∀ i, Gauge.map (π K i) A = C i := by
  obtain ⟨X,hX⟩ := gatherMat K (fun i => matrix (C i)) _ (fun i => (h i).1)
  obtain ⟨Y,hY⟩ := gatherMat K (fun i => matrix (C i)⁻¹) _ (fun i => (h i).2)
  exact ⟨ofMatrix X Y (sepMat K fun _ => by simp [hX,hY]) (sepMat K fun _ => by simp [hX,hY]),
    fun i => matrix_injective (hX i)⟩

end
variable {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    (q : ProdRing K →+* k) (hq : Function.Surjective q)
    (U : Ultrafilter I) (hu : ∀ x, q x = 0 → ∀ᶠ i in U, x i = 0)

omit [Fintype E] in
include hq in
lemma liftMat (X : MatFamily n E (Laurent p k)) :
    ∃ Y, MatFamily.map (Laurent.map q) Y = X := by
  have ex (x : Laurent p k) : ∃ y, Laurent.map q y = x := by
    choose f hf using hq
    obtain ⟨b,hb⟩ := x.exists_fil
    obtain ⟨y,hy⟩ := Laurent.exists_digit (p := p)
      (fun j => if j < b then 0 else f (x.digit j)) ⟨b, fun _ h => ite_eq_left h⟩
    refine ⟨y, Laurent.ext_digit fun j => ?_⟩
    by_cases h : j < b
    · simp [hy,h,hb _ h]
    · simp [hy,h,hf]
  choose y hy using fun e i j => ex (X e i j)
  exact ⟨fun e => Matrix.of (y e), funext fun _ => Matrix.ext fun _ _ => hy ..⟩

include hu in
lemma high (x : Laurent p R) (hx : Laurent.map q x = 0) (m : ℤ) :
    ∀ᶠ i in U, (π K i x).Fil m := by
  obtain ⟨b,hb⟩ := x.exists_fil
  have e j : ∀ᶠ i in U, x.digit j i = 0 := hu _ (by rw [← Laurent.digit_map,hx]; simp)
  have : ∀ᶠ i in U, ∀ j : Set.Ico b m, x.digit j i = 0 := eventually_all.mpr (fun _ => e _)
  filter_upwards [this] with i hi j hj
  rw [π,Laurent.digit_map]
  rcases lt_or_ge j b with h|h
  · rw [hb j h, map_zero]
  · exact hi ⟨j,h,hj⟩


include hu in
lemma highMat (X : MatFamily n E (Laurent p R))
    (h : MatFamily.map (Laurent.map q) X = 0) (m : ℤ) :
    ∀ᶠ i in U, MatFamily.Fil (MatFamily.map (π K i) X) m := by
  unfold MatFamily.Fil
  exact eventually_all.mpr fun e => eventually_all.mpr fun j => eventually_all.mpr fun k =>
    high K q U hu (X e j k) (congrArg (fun Z => Z e j k) h) _


omit [Fintype E] in
lemma eval_map {A S : Type} [CommRing A] [CommRing S]
    (f : A →+* S) (M : Model n E) :
    Gauge.map (Laurent.map f) (eval p A M) = eval p S M :=
  funext fun _ => Units.ext (Weighted.map_matrix ..)

def err {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    (σ : Equiv.Perm E) (M : Model n E) (C : Gauge n E (Laurent p A))
    (X : MatFamily n E (Laurent p A)) :=
  matrix C * MatFamily.F σ X * matrix (eval p A M)⁻¹ - X

omit [Fintype E] in
lemma map_err {A S : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [CommRing S] [ZeroCast S p] [PerfectRing S p]
    (f : A →+* S) (M : Model n E) (C : Gauge n E (Laurent p A)) (X) :
    MatFamily.map (Laurent.map f) (err σ M C X) =
      err σ M (Gauge.map (Laurent.map f) C) (MatFamily.map (Laurent.map f) X) := by
  unfold err
  rw [map_sub,map_mul,map_mul,← MatFamily.F_map,
      ← matrix_map,← matrix_map,map_inv,eval_map]

include hq hu in
lemma eventually_bound_aux [DM] (σ : Equiv.Perm E) (A : Gauge n E (Laurent p R)) :
    ∃ D : ℤ, ∀ᶠ i in U, Bound σ (Gauge.map (π K i) A) D := by
  obtain ⟨H,M,hH,hm⟩ := exists_normal σ (Gauge.map (Laurent.map q) A)
  obtain ⟨d,⟨P⟩⟩ := Plan.exists_plan σ M
  obtain ⟨X,hX⟩ := liftMat K q hq (matrix H)
  obtain ⟨Y,hY⟩ := liftMat K q hq (matrix H⁻¹)
  obtain ⟨a,ha⟩ := MatFamily.exists_fil X
  obtain ⟨b,hb⟩ := MatFamily.exists_fil Y
  let D := max d (-min a b)
  have e₁ : MatFamily.map (Laurent.map q) (X*Y-1) = 0 := by simp [hX,hY]
  have e₂ : MatFamily.map (Laurent.map q) (err σ M A X) = 0 := by
    rw [map_err, hX, err, ← matrix_F, ← map_mul, ← map_mul]
    unfold Normal at hH
    rw [hH, mul_inv_cancel_right, sub_self]
  use D
  filter_upwards [highMat K q U hu _ e₁ 1, highMat K q U hu _ e₂ (2*d + D + 1)] with i h₁ h₂
  rw [map_sub,map_mul,map_one] at h₁
  obtain ⟨G,hG,hb⟩ := of_near_inverse
    ((ha.weaken (by unfold D; omega : -D ≤ a)).map (pr K i))
    ((hb.weaken (by unfold D; omega : -D ≤ b)).map (pr K i)) h₁
  rw [π, map_err, ← hG] at h₂
  obtain ⟨_,hg,bg⟩ := P.approx hb h₂
  exact ⟨_,_,hg,bg,P.mono (le_max_left ..),hm⟩

lemma eventually_bound [DM] (σ : Equiv.Perm E)
    (C : ∀ i, Gauge n E (Laurent p (K i))) (N : ℤ) (h : ∀ i, Bounded (C i) N) :
    ∃ D : ℤ, ∀ᶠ i in U, Bound σ (C i) D := by
  obtain ⟨A,rfl⟩ : ∃ A, (fun i => Gauge.map (π K i) A) = C :=
    let ⟨_,ha⟩ := gatherGauge K C N h; ⟨_,funext ha⟩
  obtain ⟨k,_,q,hq,hu⟩ := ultra_exists K U
  have : ZeroCast k p := ZeroCast.map p q
  have : CharP k p := ZeroCast.charP k p
  have : IsAlgClosed k := algClosed K q hq
  exact eventually_bound_aux K q hq U hu σ A

end Ultra

public section

lemma Bound.mono {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {C : Gauge n E (Laurent p k)} {d D : ℤ}
    (h : Bound σ C d) (hle : d ≤ D) : Bound σ C D :=
  let ⟨_,_,hn,hb,⟨P⟩,hm⟩ := h
  ⟨_,_,hn,hb.weaken hle,P.mono hle,hm⟩

variable (p n σ) in
lemma uniform [DM] (N : ℤ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
        (C : Gauge n E (Laurent p k)), C.Bounded N → Bound σ C D := by
  by_contra! h
  choose K _ _ _ C h g using h
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨D,hd⟩ := Ultra.eventually_bound K U σ C N h
  have hm : ∀ᶠ i in U, D.toNat ≤ i :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,hi,gi⟩ := (hd.and hm).exists
  exact g i (hi.mono (by omega))

end
end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
