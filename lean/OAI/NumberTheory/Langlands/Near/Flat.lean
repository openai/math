module

public import OAI.NumberTheory.Langlands.Near.Dream
public import OAI.NumberTheory.Langlands.Tilt
import OAI.NumberTheory.Langlands.Near.Flash

/-!
# Tilt of closed row algebras
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open Filter Topology

abbrev Snow (p : ℕ) [Fact p.Prime] : Type := unitBall (Tilt p (Cp p))

variable {p : ℕ} [Fact p.Prime] {X : Type}

/-- The n'th Cp-projection. -/
def melt (n : ℕ) : Snow p →*₀ Cp p where
  toFun x := x.val.val n
  map_zero' := Tilt.val_zero n
  map_one' := Tilt.val_one n
  map_mul' x y := Tilt.val_mul x.val y.val n

lemma ext_melt {x y : Snow p} (h : ∀ n, melt n x = melt n y) : x = y :=
  Subtype.ext (Tilt.ext h)

lemma melt_le (n : ℕ) (x : Snow p) : ‖melt n x‖ ≤ 1 := by
  have : ‖melt n x‖ ^ p ^ n ≤ 1 :=
    (Tilt.norm_val_pow_eq_norm x.val n).trans_le x.property
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp this

lemma melt_pow (n k : ℕ) (x : Snow p) : melt (n+k) x ^ p ^ k = melt n x :=
  Tilt.val_pow_p_pow x.val k n

lemma melt_error (n : ℕ) (x y : Snow p) :
    ‖melt n (x+y) - (melt n x + melt n y)‖ ≤ err p :=
  (Tilt.norm_val_add_sub_le x.val y.val n).trans <|
    mul_le_of_le_one_right (err_pos p).le (max_le (melt_le n x) (melt_le n y))

/-- Shift by taking roots. -/
def chill (k : ℕ) (x : Snow p) : Snow p :=
  ⟨⟨fun n => melt (k+n) x, fun n => x.val.val_pow_p (k+n)⟩, by
    rw [mem_unitBall,← Tilt.norm_val_zero]; exact melt_le k x⟩

lemma melt_chill (n k : ℕ) (x : Snow p) : melt n (chill k x) = melt (k+n) x := rfl

lemma chill_pow (k : ℕ) (x : Snow p) : chill k x ^ p ^ k = x := by
  refine ext_melt fun n => ?_
  rw [map_pow,melt_chill,Nat.add_comm k,melt_pow]

def flake (x : X → Snow p) (n : ℕ) : Row X (Cp p) :=
  Row.of (fun t => melt n (x t)) fun _ => melt_le _ _

@[simp] lemma flake_apply (x : X → Snow p) (n : ℕ) (t : X) :
    flake x n t = melt n (x t) := rfl

lemma tidy_flake (x : X → Snow p) (n : ℕ) : ‖flake x n‖ ≤ 1 :=
  Row.bound zero_le_one fun _ => melt_le n _

variable {A : Subalgebra (Cp p) (Row X (Cp p))}

def Flurry (A : Subalgebra (Cp p) (Row X (Cp p))) (x : X → Snow p) : Prop :=
  ∀ n, flake x n ∈ A

variable {x y : X → Snow p}

lemma flurry_const (z : Snow p) : Flurry A (fun _ => z) :=
  fun n => A.algebraMap_mem (melt n z)

lemma Flurry.shift (hx : Flurry A x) (k : ℕ) : Flurry A (fun t => chill k (x t)) :=
  fun n => hx (k+n)

lemma Flurry.mul (hx : Flurry A x) (hy : Flurry A y) : Flurry A (x*y) := by
  intro n
  have : flake (x*y) n = flake x n * flake y n := Row.ext fun t => map_mul (melt n) (x t) (y t)
  exact this.symm ▸ A.mul_mem (hx n) (hy n)

lemma Flurry.neg (hx : Flurry A x) : Flurry A (-x) := by
  rw [← neg_one_mul]
  exact (flurry_const (-1)).mul hx

variable [Nonempty X]

/-- A coherent root system belongs to a closed algebra as soon as it does
approximately at every level, by powering. -/
lemma frozen {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
    [NormedAlgebra ℚ_[p] B]
    {S : Set B} (c : IsClosed S) (pw : ∀ z ∈ S, ∀ n : ℕ, z^n ∈ S)
    {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) {z : B}
    (h : ∀ k : ℕ, ∃ y, y^(p^k) = z ∧ ‖y‖ ≤ 1 ∧ ∃ w ∈ S, ‖y-w‖ ≤ r) : z ∈ S := by
  rw [← c.closure_eq,Metric.mem_closure_iff]
  intro ε he
  have t : Tendsto (fun k => r * max r (err p)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r0.trans (le_max_left ..)) (max_lt r1 (err_small p))).const_mul r
  obtain ⟨k,hk⟩ := (t.eventually (gt_mem_nhds he)).exists
  obtain ⟨y,rfl,hy,w,wm,d⟩ := h k
  refine ⟨_,pw _ wm (p^k),?_⟩
  rw [dist_comm,dist_eq_norm]
  exact (flash p r0 r1.le hy ((norm_sub_rev ..).trans_le d) k).trans_lt hk
variable (c : IsClosed (A : Set (Row X (Cp p))))
include c

lemma Flurry.add (hx : Flurry A x) (hy : Flurry A y) : Flurry A (x+y) := by
  intro n
  refine frozen (p := p) c (fun _ h => A.pow_mem h)
    (err_pos p).le (err_small p) fun k =>
      ⟨flake (x+y) (n+k), Row.ext fun t => melt_pow n k ((x+y) t), tidy_flake _ _,
        _, A.add_mem (hx (n+k)) (hy (n+k)),
        Row.bound' fun t => melt_error (n+k) (x t) (y t)⟩

/-- Ring of flat functions for a closed row algebra. -/
def flakes (c : IsClosed (A : Set (Row X (Cp p)))) : Subring (X → Snow p) where
  carrier := {x | Flurry A x}
  mul_mem' := Flurry.mul
  add_mem' := Flurry.add c
  neg_mem' := Flurry.neg
  one_mem' := flurry_const 1
  zero_mem' := flurry_const 0

lemma Roots.frost {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (hr : Roots p A r)
    {a} (ha : a ∈ A) (ta : ‖a‖ ≤ 1) :
    ∃ x, Flurry A x ∧ ‖flake x 0 - a‖ ≤ r := by
  -- Iterate approximate roots.
  let S := {z : Row X (Cp p) // z ∈ A ∧ ‖z‖ ≤ 1}
  have step (z : S) : ∃ w : S, ‖w.val ^ p - z.val‖ ≤ r := by
    obtain ⟨w,hw,tw,d⟩ := hr z.val z.property.1 z.property.2
    exact ⟨⟨w,hw,tw⟩, (norm_sub_rev ..).trans_le d⟩
  choose f hf using step
  let u : ℕ → S := Nat.rec ⟨a,ha,ta⟩ fun _ => f
  let g (n k : ℕ) := (u (k+n)).val ^ p ^ k
  have gap (n k) : dist (g n (k+1)) (g n k) ≤ r * max r (err p)^k := by
    unfold g
    rw [dist_eq_norm, add_right_comm k, pow_succ', pow_mul]
    exact flash p r0 r1.le (u (k+n)).property.2 (hf _) k
  have v (n) : CauchySeq (g n) :=
    cauchySeq_of_le_geometric _ _ (max_lt r1 (err_small p)) fun k =>
      (dist_comm ..).trans_le (gap n k)
  choose w hw using fun n => cauchySeq_tendsto_of_complete (v n)
  have wp (n) : w (n+1) ^ p = w n := by
    refine tendsto_nhds_unique ((hw (n+1)).pow p)
      (((hw n).comp (tendsto_add_atTop_nat 1)).congr fun k => ?_)
    change g n (k+1) = _
    unfold g
    rw [pow_succ,pow_mul,add_right_comm k,add_assoc]
  have won : ‖w 0‖ ≤ 1 :=
    le_of_tendsto' (hw 0).norm fun k => tidy_pow (u (k+0)).property.2 _
  let x : X → Snow p := fun t =>
    ⟨⟨fun n => w n t, fun n => DFunLike.congr_fun (wp n) t⟩, by
      rw [mem_unitBall,← Tilt.norm_val_zero]
      exact ((w 0).le t).trans won⟩
  have xe (n) : flake x n = w n := Row.ext fun _ => rfl
  refine ⟨x,fun n => ?_,?_⟩
  · rw [xe]
    exact c.mem_of_tendsto (hw n)
      (.of_forall fun k => A.pow_mem (u (k+n)).property.1 _)
  rw [xe,← dist_eq_norm]
  refine le_of_tendsto' ((hw 0).dist tendsto_const_nhds) fun k => ?_
  induction k with
  | zero =>
    have : g 0 0 = a := by simp [g,u]
    simpa [this] using r0
  | succ k ih =>
    refine (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((gap 0 k).trans ?_) ih)
    exact mul_le_of_le_one_right r0 (pow_le_one₀ (le_max_of_le_left r0)
      (max_lt r1 (err_small p)).le)

omit c

lemma melt_lift {a : Cp p} (ha : ‖a‖ ≤ 1) : ∃ x, melt 0 x = a := by
  choose f hf using fun b : Cp p => IsAlgClosed.exists_pow_nat_eq b (Fact.out : p.Prime).pos
  let u : ℕ → Cp p := Nat.rec a fun _ => f
  let z : Tilt p (Cp p) := ⟨u,fun n => hf (u n)⟩
  exact ⟨⟨z,by rw [mem_unitBall,← Tilt.norm_val_zero]; exact ha⟩,rfl⟩

@[simp] lemma norm_melt (x : Snow p) : ‖melt 0 x‖ = ‖x‖ :=
  Tilt.norm_val_zero x.val

lemma norm_snow_le (x : Snow p) : ‖x‖ ≤ 1 := x.property

lemma melt_back {x y : Snow p} {r : ℝ} (e : err p ≤ r)
    (h : ‖melt 0 x - melt 0 y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [← norm_melt]
  have d := melt_error 0 (x-y) y
  rw [sub_add_cancel,add_comm,← sub_sub] at d
  simpa using NA.sub_le h (d.trans e)

lemma sums_error {M E : Type*} [AddCommMonoid M] [SeminormedAddCommGroup E]
    [IsUltrametricDist E] (f : M → E) (h0 : f 0 = 0)
    {r : ℝ} (rh : 0 ≤ r) (hf : ∀ x y, ‖f (x+y) - (f x + f y)‖ ≤ r)
    {ι : Type*} (s : Finset ι) (x : ι → M) :
    ‖f (∑ i ∈ s, x i) - ∑ i ∈ s, f (x i)‖ ≤ r := by
  classical
  induction s using Finset.induction with
  | empty => simpa [h0] using rh
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact NA.sub_trans_le (hf ..) (by simpa using ih)

lemma melt_sums {ι : Type*} (n : ℕ) (s : Finset ι) (x : ι → Snow p) :
    ‖melt n (∑ i ∈ s, x i) - ∑ i ∈ s, melt n (x i)‖ ≤ err p :=
  sums_error (melt n) (map_zero _) (err_pos p).le (melt_error n) s x

end OAI.NumberTheory.Langlands.Near
