module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtCoeff

/-!
# Line periods with prescribed zeros

A scalar period here is a cycle which at each leg i is t to some
order r(i), times a unit. The jet space consists of the tuples of
B⁺_dR-jets up to those lengths.

* Such periods exist, for sum r(i) equal to the degree.
* The cycles of that degree project onto the jet space, with
  kernel one copy of E via the period.
* Hence the period has Galois action by a scalar.
* Two choices of periods to be used in the H¹ argument: for degree
  below h, complementary periods multiplying to the t period; for
  degree at least h, a multiple of the t period.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.H1

open Arith.Local Deep Matrix Model

variable {p : ℕ} [Fact p.Prime] {M : Model p} {h : ℕ}

variable (p) in
abbrev Jet (n : ℕ) := BT p (integers ℂ_[p]) n

lemma Jet.nontrivial (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) : Nontrivial (Jet p n) :=
  RingHom.domain_nontrivial (BT.θ (show 0 < (n:ℕ∞) by exact_mod_cast hn)).toRingHom

lemma Jet.proj_act (n : ℕ) (g : GQp p) (x : BDPlus p) :
    BPos.proj n (BDPlus.act g x) = BT.act g (BPos.proj n x) := by
  rw [BDPlus.act_def, BT.act_def, BPos.map_proj]

section
variable (M)

private lemma eval_t_dvd (x : BDPlus p) :
    M.eval M.t ∣ x ↔ BDPlus.θ p x = 0 := by
  rw [M.eval_t]
  exact ((BD.t_parameter (eps p)).ker _).symm

private lemma eval_dvd (n : ℕ) (x : M.A) :
    (M.eval M.t)^n ∣ M.eval x ↔ M.t^n ∣ x := by
  constructor
  · induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      intro hd
      have hx := (M.dvd_iff_res _).mpr ((eval_t_dvd M _).mp ((dvd_mul_right ..).trans hd))
      obtain ⟨y, rfl⟩ := hx
      have hne := (map_ne_zero_iff _ M.eval_injective).mpr M.t_ne
      rw [map_mul, mul_dvd_mul_iff_left hne] at hd
      exact mul_dvd_mul_left _ (ih _ hd)
  · rw [← map_pow]; exact map_dvd _

private lemma eval_approx (n : ℕ) (x : BDPlus p) :
    ∃ y, M.eval M.t ^ n ∣ x - M.eval y := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := M.surjective_res (BDPlus.θ p x)
    dsimp only at ha
    have hd : M.eval M.t ∣ x - M.eval a := by rw [eval_t_dvd, map_sub, ha, sub_self]
    obtain ⟨z, hz⟩ := hd
    obtain ⟨b, hb⟩ := ih z
    refine ⟨a + M.t*b, ?_⟩
    rw [map_add, map_mul, ← sub_sub, hz, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ hb

private lemma proj_zero (n : ℕ) (x : BDPlus p) :
    BPos.proj n x = 0 ↔ M.eval M.t ^ n ∣ x := by
  rw [BPos.proj_zero, eval_t, BPos.mem_fil_t]

private lemma surj_proj (n : ℕ) (x : Jet p n) :
    ∃ y, BPos.proj n (M.eval y) = x := by
  obtain ⟨a, rfl⟩ := BPos.proj_surj n x
  obtain ⟨b, hb⟩ := eval_approx M n a
  exact ⟨b, by rwa [eq_comm, ← sub_eq_zero, ← map_sub, proj_zero M]⟩

/-- Jet at a point. -/
def jet (i : ZMod h) (n : ℕ) : M.C h →ₐ[ℚ_[p]] Jet p n :=
  (BPos.proj n).comp (M.eval.comp (Pi.evalAlgHom _ _ i))

lemma jet_apply (i : ZMod h) (n : ℕ) (x : M.C h) :
    jet M i n x = BPos.proj n (M.eval (x i)) := rfl

lemma jet_act (i : ZMod h) (n : ℕ) (g : GQp p) (x : M.C h) :
    jet M i n (g • x) = BT.act g (jet M i n x) := by
  rw [jet_apply, jet_apply, Pi.smul_apply, M.eval_act, Jet.proj_act]

lemma jet_zero (i : ZMod h) (n : ℕ) (x : M.C h) :
    jet M i n x = 0 ↔ M.t ^ n ∣ x i := by rw [jet_apply, proj_zero M, eval_dvd]

end

variable (M h) in
/-- A scalar cycle with zeros of specified orders at t (and no other zeros). -/
structure Period (d : ℤ) where
  r : ZMod h → ℕ
  τ : M.C h
  homog : M.Homogeneous d τ
  assoc (i) : Associated (τ i) (M.t ^ r i)

namespace Period

variable {d d' : ℤ} (L : Period M h d)

lemma ne (i) : L.τ i ≠ 0 :=
  (L.assoc i).ne_zero_iff.mpr (pow_ne_zero _ M.t_ne)

lemma cancel {x y} (hxy : L.τ * x = L.τ * y) : x = y :=
  funext fun i => mul_left_cancel₀ (L.ne i) (congrFun hxy i)

lemma zero (i) : jet M i (L.r i) L.τ = 0 :=
  (jet_zero ..).mpr (L.assoc i).symm.dvd

lemma zero_short (i) (n : ℕ) (hn : n ≤ L.r i) : jet M i n L.τ = 0 :=
  (jet_zero ..).mpr ((pow_dvd_pow _ hn).trans (L.assoc i).symm.dvd)

lemma hi_ne (i) : M.hi (L.τ i) ≠ 0 :=
  (map_ne_zero_iff _ M.hi_injective).mpr (L.ne i)

lemma divide (x : M.C h) (hx : M.Homogeneous (d+d') x)
    (hz : ∀ i, jet M i (L.r i) x = 0) :
    ∃ y, M.Homogeneous d' y ∧ x = L.τ * y := by
  have hd (i) : L.τ i ∣ x i :=
    (L.assoc i).dvd.trans ((jet_zero ..).mp (hz i))
  choose y hy using hd
  obtain rfl : x = L.τ * y := funext hy
  refine ⟨y, fun i => ?_, rfl⟩
  apply mul_left_cancel₀ (L.hi_ne i)
  have hi := hx i
  rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul] at hi
  rw [hi, L.homog i, mul_mul_mul_comm (_ ^ (ite _ d 0)),
    ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  split <;> simp

/-- The jet kernel is one copy of E. -/
def put : M.E h →ₗ[ℚ_[p]] M.C h where
  toFun x := L.τ * M.incl h x
  map_add' _ _ := by rw [map_add, mul_add]
  map_smul' _ _ := by rw [map_smul, mul_smul_comm]; rfl

lemma put_apply (x) : L.put x = L.τ * M.incl h x := rfl

lemma put_mul (x y) : L.put (x*y) = L.put x * M.incl h y := by
  rw [put_apply, put_apply, map_mul, mul_assoc]

lemma put_one : L.put 1 = L.τ := by rw [put_apply, map_one, mul_one]

lemma put_zero (i x) : jet M i (L.r i) (L.put x) = 0 := by
  rw [put_apply, map_mul, L.zero, zero_mul]

variable [NeZero h]

lemma put_homog (x) : M.Homogeneous d (L.put x) := by
  simpa only [add_zero, put_apply] using L.homog.mul (M.incl_homogeneous x)

lemma put_injective : Function.Injective L.put :=
  fun _ _ he => M.isometry_incl.injective (L.cancel he)

lemma put_range (x : M.C h) (hx : M.Homogeneous d x)
    (hz : ∀ i, jet M i (L.r i) x = 0) : ∃ y, L.put y = x := by
  obtain ⟨z, hm, rfl⟩ := L.divide (d' := 0) x (by rwa [add_zero]) hz
  obtain ⟨y, rfl⟩ := M.incl_range z hm
  exact ⟨y, rfl⟩

lemma put_embedding : Topology.IsEmbedding L.put :=
  (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr L.put_injective)).isEmbedding

lemma alpha_exists (g : GQp p) : ∃ y, L.put y = g • L.τ :=
  L.put_range _ (L.homog.act _) (fun i => by rw [jet_act, L.zero, map_zero])

/-- Scalar action on the period. -/
def alpha (g : GQp p) := (L.alpha_exists g).choose

lemma put_alpha (g : GQp p) : L.put (L.alpha g) = g • L.τ :=
  (L.alpha_exists g).choose_spec

lemma alpha_continuous : Continuous L.alpha := by
  rw [L.put_embedding.continuous_iff]
  simp only [Function.comp_def, put_alpha]
  exact continuous_id.smul continuous_const

lemma alpha_one : L.alpha 1 = 1 := by
  apply L.put_injective
  rw [put_alpha, one_smul, put_one]

lemma alpha_ne (g) : L.alpha g ≠ 0 := by
  intro hg
  have h0 : g • L.τ = 0 := by rw [← put_alpha, hg, map_zero]
  exact L.ne 0 (congrFun ((smul_eq_zero_iff_eq g).mp h0) 0)

lemma act_put (g : GQp p) (x) (hg : g • M.incl h x = M.incl h x) :
    g • L.put x = L.put (L.alpha g * x) := by
  rw [put_apply, smul_mul', hg, put_mul, put_alpha]

lemma alpha_mul (g k : GQp p) (hg : ∀ x, g • M.incl h x = M.incl h x) :
    L.alpha (g*k) = L.alpha g * L.alpha k := by
  apply L.put_injective
  rw [put_alpha, mul_smul, ← L.put_alpha k, act_put _ _ _ (hg _)]

/-- Fix the transition defect of a cycle, by a multiple of the period. -/
private lemma fix (a : M.C h) : ∃ y : M.C h, M.Homogeneous d (a - L.τ * y) := by
  let w (i : ZMod h) := (p : M.L) ^ (if i+1 = 0 then d else 0)
  obtain ⟨y, hy⟩ := M.solve_add (fun _ => 1) (fun _ => one_ne_zero) (by simp [M.pivot_one])
    (fun i => (M.hi (a i) - w i * M.lo (a (i+1))) / M.hi (L.τ i))
  refine ⟨y, fun i => ?_⟩
  specialize hy i
  rw [one_mul, eq_div_iff (L.hi_ne i), L.homog i] at hy
  simp only [Pi.sub_apply, Pi.mul_apply, map_sub, map_mul, L.homog i]
  unfold w at hy
  linear_combination -hy

/-- Interpolate jets by cycles. -/
lemma interpolate (x : ∀ i, Jet p (L.r i)) :
    ∃ z, M.Homogeneous d z ∧ ∀ i, jet M i (L.r i) z = x i := by
  choose a ha using fun i => surj_proj M (L.r i) (x i)
  obtain ⟨y, hy⟩ := L.fix a
  refine ⟨_, hy, fun i => ?_⟩
  rw [map_sub, map_mul, L.zero, zero_mul, sub_zero]
  exact ha i

end Period

/-- If lifts exist in a linear relation, they can be chosen linearly. -/
lemma linear_lift {k X Y : Type*} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (P : X → Y → Prop)
    (add : ∀ x x' y y', P x y → P x' y' → P (x+x') (y+y'))
    (smul : ∀ (c : k) x y, P x y → P (c • x) (c • y))
    (ex : ∀ x, ∃ y, P x y) :
    ∃ f : X →ₗ[k] Y, ∀ x, P x (f x) := by
  have zero : P 0 0 := by
    obtain ⟨y, h⟩ := ex 0
    simpa only [zero_smul] using smul 0 _ _ h
  let U : Submodule k (X × Y) := {
    carrier := {z | P z.1 z.2}
    add_mem' := add _ _ _ _
    zero_mem' := zero
    smul_mem' := fun c _ => smul c _ _ }
  let g := (LinearMap.fst k X Y).comp U.subtype
  have surj : Function.Surjective g := by
    intro x
    obtain ⟨y, h⟩ := ex x
    exact ⟨⟨(x,y), h⟩, rfl⟩
  obtain ⟨f, hf⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  refine ⟨(LinearMap.snd ..).comp (U.subtype.comp f), fun x => ?_⟩
  have he : g (f x) = x := DFunLike.congr_fun hf x
  exact Eq.mp (congrArg (P · (f x).val.2) he) (f x).prop

namespace Period
variable {d d' : ℤ} [NeZero h]

lemma wrap_sum (h : ℕ) [NeZero h] (d : ℤ) :
    (∑ i : ZMod h, if i+1=0 then d else 0) = d :=
  (Equiv.sum_comp (Equiv.addRight (1 : ZMod h)) (fun i => if i=0 then d else 0)).trans (by simp)

variable (M) in
/-- A period with desired lengths. Divide the desired multiplicative
equation through by t-powers. The resulting coefficient has total pivot
zero, so admits a unit solution. -/
lemma prescribed (r : ZMod h → ℕ) (sum : ∑ i, (r i : ℤ) = d) :
    ∃ L : Period M h d, L.r = r := by
  let a (i) := M.t ^ r i
  let w (i : ZMod h) := if i+1=0 then d else 0
  let b (i) := (p : M.L) ^ w i * M.lo (a (i+1)) / M.hi (a i)
  have ne (i) : a i ≠ 0 := pow_ne_zero _ M.t_ne
  have nhi (i) := (map_ne_zero_iff _ M.hi_injective).mpr (ne i)
  have nlo (i) := (map_ne_zero_iff _ M.lo_injective).mpr (ne i)
  have np (i) : (p : M.L) ^ w i ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have nb (i) : b i ≠ 0 := div_ne_zero (mul_ne_zero (np _) (nlo _)) (nhi _)
  let c (i) := M.pivot (M.lo (a i))

  have diff (i) : M.pivot (M.hi (a i)) = r i + c i := by
    simp only [a, c, map_pow, M.pivot_pow, M.pivot_hi_t, mul_add, mul_one]
  have pb (i) : M.pivot (b i) = w i + c (i+1) - (r i + c i) := by
    unfold b
    rw [M.pivot_div (mul_ne_zero (np _) (nlo _)) (nhi _),
      M.pivot_mul (np _) (nlo _), M.pivot_p_zpow, diff]
  have shift : ∑ i, c (i+1) = ∑ i, c i := Equiv.sum_comp (Equiv.addRight 1) c
  have ps : ∑ i, M.pivot (b i) = 0 := by
    simp_rw [pb]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      shift, sum, show ∑ i, w i = d from wrap_sum .., sub_self]
  obtain ⟨u, hu, eq⟩ := M.solve_unit b nb ps
  have hm : M.Homogeneous d (a*u) := fun i => by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, eq]
    unfold b
    rw [← mul_assoc, mul_div_cancel₀ _ (nhi _), mul_assoc]
  exact ⟨⟨r, _, hm, fun i => associated_mul_unit_left _ _ (hu i)⟩, rfl⟩

variable (M h) in
/-- The t period. -/
def T : Period M h h where
  r _ := 1
  τ := M.tCycle h
  homog := M.tCycle_homogeneous h
  assoc i := by
    have unit : IsUnit (p : M.A) := by
      rw [← map_natCast (algebraMap ℚ_[p] M.A)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).map _
    rw [pow_one, tCycle, mul_comm]
    exact associated_mul_unit_left _ _ (unit.pow _)

lemma alpha_T (g : GQp p) :
    (T M h).alpha g = algebraMap ℚ_[p] (M.E h) (cyc p g).val := by
  apply (T M h).put_injective
  rw [put_alpha, put_apply, AlgHom.commutes, mul_comm, ← Algebra.smul_def]
  exact M.act_tCycle _ _

lemma alpha_prod {L : Period M h d} {L' : Period M h d'} {e : ℤ} {S : Period M h e}
    (prod : L.τ * L'.τ = S.τ) (g) :
    L.alpha g * L'.alpha g = S.alpha g := by
  apply S.put_injective
  rw [put_alpha, put_apply, ← prod, map_mul, mul_mul_mul_comm,
    ← L.put_apply, ← L'.put_apply, put_alpha, put_alpha, smul_mul']

def Active (L : Period M h d) : Finset (ZMod h) :=
  Finset.univ.filter (fun i => 0 < L.r i)

lemma mem_active (L : Period M h d) (i) : i ∈ L.Active ↔ 0 < L.r i := by simp [Active]

lemma T_active : (T M h).Active = Finset.univ := by simp [Active, T]

variable (M h) in
/-- In the subunit slope case choose a complementary pair with product T. -/
lemma low (hd : 0 < d) (lt : d < h) :
    ∃ (L : Period M h d) (L' : Period M h (h-d)),
      L.τ * L'.τ = (T M h).τ ∧ (∀ i, L.r i + L'.r i = 1) := by
  have hc : d.toNat ≤ (Finset.univ : Finset (ZMod h)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq hc
  let r (i : ZMod h) : ℕ := if i ∈ s then 1 else 0
  have sum : ∑ i, (r i : ℤ) = d := by
    simp [r, hs, hd.le]
  obtain ⟨L, lengths⟩ := prescribed M r sum
  have le (i) : L.r i ≤ 1 := by rw [lengths]; unfold r; split <;> simp
  obtain ⟨y, homog, he⟩ := L.divide (d' := h-d) (T M h).τ
    (by simpa using (T M h).homog) (fun i => (T M h).zero_short i _ (le i))
  let r' i := 1 - L.r i
  have plus i : L.r i + r' i = 1 := Nat.add_sub_of_le (le i)
  have assoc i : Associated (y i) (M.t ^ r' i) := by
    refine Associated.of_mul_left ?_ (L.assoc i) (L.ne i)
    rw [← pow_add, plus, ← Pi.mul_apply, ← he]
    exact (T M h).assoc i
  exact ⟨L, ⟨r', y, homog, assoc⟩, he.symm, plus⟩

lemma active_sum {L : Period M h d} {L' : Period M h d'}
    (plus : ∀ i, L.r i + L'.r i = 1) : L.Active.card + L'.Active.card = h := by
  have hc : L'.Active = L.Activeᶜ := by
    ext i
    rw [mem_active, Finset.mem_compl, mem_active]
    specialize plus i
    omega
  rw [hc, Finset.card_add_card_compl, ZMod.card]

variable (M h) in
lemma high (gt : (h : ℤ) < d) :
    ∃ (L : Period M h d) (S : Period M h (d-h)),
      (T M h).τ * S.τ = L.τ ∧ L.Active = Finset.univ := by
  let r (i : ZMod h) := if i=0 then (d-h).toNat else 0
  have sum : ∑ i, (r i : ℤ) = d-h := by simp [r]; omega
  obtain ⟨S, -⟩ := prescribed M r sum
  let L : Period M h d := {
    r := fun i => 1 + S.r i
    τ := (T M h).τ * S.τ
    homog := by simpa using (T M h).homog.mul S.homog
    assoc := fun i => by rw [pow_add]; exact ((T M h).assoc i).mul_mul (S.assoc i) }
  refine ⟨L, S, rfl, Finset.eq_univ_of_forall (fun i => (L.mem_active i).mpr ?_)⟩
  exact Nat.add_pos_left Nat.one_pos _

end Period

/-! ## The vector case -/

variable {w : Type}

section
variable {k R S : Type} [CommRing k]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  (f : R →ₐ[k] S)

/-- Vector map. -/
def vec : (w → R) →ₗ[k] (w → S) where
  toFun x j := f (x j)
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => map_smul f _ _

lemma vec_apply (x : w → R) (j) : vec f x j = f (x j) := rfl

lemma vec_scale (a : R) (x : w → R) : vec f (a • x) = f a • vec f x :=
  funext fun _ => map_mul f _ _

lemma vec_injective (hf : Function.Injective f) : Function.Injective (vec f (w:=w)) :=
  fun _ _ he => funext fun j => hf (congrFun he j)

variable [Fintype w]

lemma vec_mul (A : Matrix w w R) (x) :
    vec f (A *ᵥ x) = A.map f *ᵥ vec f x := by
  funext j
  change f (∑ i, _ * _) = ∑ i, f _ * f _
  simp only [map_sum, map_mul]

lemma vec_dot (x y : w → R) : vec f x ⬝ᵥ vec f y = f (x ⬝ᵥ y) := by
  simp [dotProduct, vec_apply]

end

variable {d d' : ℤ}

/-- Column of homogeneous cycles. -/
def Sect (d : ℤ) (x : w → M.C h) : Prop := ∀ j, M.Homogeneous d (x j)

namespace Sect
variable {x y : w → M.C h}

lemma zero : Sect d (0 : w → M.C h) := fun _ => Homogeneous.zero

lemma add (hx : Sect d x) (hy : Sect d y) : Sect d (x+y) :=
  fun j => (hx j).add (hy j)

lemma sub (hx : Sect d x) (hy : Sect d y) : Sect d (x-y) :=
  fun j => (hx j).sub (hy j)

lemma smul (hx : Sect d x) (a : ℚ_[p]) : Sect d (a • x) :=
  fun j => (hx j).smul a

lemma dot [Fintype w] (hx : Sect d x) (hy : Sect d' y) :
    M.Homogeneous (d+d') (x ⬝ᵥ y) :=
  Finset.sum_induction _ _ (fun _ _ => Homogeneous.add)
    Homogeneous.zero (fun j _ => (hx j).mul (hy j))

end Sect

variable (M) in
def jetVec (i : ZMod h) (n : ℕ) : (w → M.C h) →ₗ[ℚ_[p]] (w → Jet p n) :=
  vec (jet M i n)

lemma jetVec_apply (i : ZMod h) (n : ℕ) (x : w → M.C h) j :
    jetVec M i n x j = jet M i n (x j) := rfl

namespace Period
variable (L : Period M h d)

/-- Vector period embedding. -/
def V : (w → M.E h) →ₗ[ℚ_[p]] (w → M.C h) where
  toFun x j := L.put (x j)
  map_add' _ _ := funext fun _ => map_add L.put _ _
  map_smul' _ _ := funext fun _ => map_smul L.put _ _

lemma V_eq (x : w → M.E h) : L.V x = L.τ • vec (M.incl h) x := rfl

lemma V_apply (x : w → M.E h) j : L.V x j = L.put (x j) := rfl

lemma jet_V_short (x : w → M.E h) (i) (n) (hn : n ≤ L.r i) :
    jetVec M i n (L.V x) = 0 := by
  rw [V_eq, jetVec, vec_scale, L.zero_short i n hn, zero_smul]

lemma jet_V (x : w → M.E h) (i) : jetVec M i (L.r i) (L.V x) = 0 :=
  L.jet_V_short x i _ le_rfl

lemma V_dot [Fintype w] {L' : Period M h d'} {e : ℤ} {S : Period M h e}
    (prod : L.τ * L'.τ = S.τ) (x y : w → M.E h) :
    L.V x ⬝ᵥ L'.V y = S.put (x ⬝ᵥ y) := by
  rw [V_eq, V_eq, smul_dotProduct, dotProduct_smul, vec_dot, ← mul_smul, prod,
    smul_eq_mul, put_apply]

variable [NeZero h]

lemma V_sect (x : w → M.E h) : Sect d (L.V x) :=
  fun _ => L.put_homog _

lemma V_injective : Function.Injective (L.V (w:=w)) :=
  fun _ _ he => funext fun j => L.put_injective (congrFun he j)

lemma V_embedding [Fintype w] : Topology.IsEmbedding (L.V (w:=w)) :=
  (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr L.V_injective)).isEmbedding

lemma V_range (x : w → M.C h) (hx : Sect d x)
    (hz : ∀ i, jetVec M i (L.r i) x = 0) : ∃ y, L.V y = x := by
  choose y hy using fun j => L.put_range _ (hx j) (fun i => congrFun (hz i) j)
  exact ⟨y, funext hy⟩

lemma interpolateVec (u : ∀ i, w → Jet p (L.r i)) :
    ∃ x, Sect d x ∧ ∀ i, jetVec M i (L.r i) x = u i := by
  choose x hx eq using fun j => L.interpolate (fun i => u i j)
  exact ⟨x, hx, fun i => funext fun j => eq j i⟩

lemma interpolate_linear {X : Type} [AddCommGroup X] [Module ℚ_[p] X]
    (u : ∀ i, X →ₗ[ℚ_[p]] (w → Jet p (L.r i))) :
    ∃ x : X →ₗ[ℚ_[p]] (w → M.C h), ∀ k, Sect d (x k) ∧
      ∀ i, jetVec M i (L.r i) (x k) = u i k := by
  apply linear_lift (fun k z => Sect d z ∧ ∀ i, jetVec M i (L.r i) z = u i k)
  · exact fun _ _ _ _ h g =>
      ⟨h.1.add g.1, fun i => by rw [map_add, map_add, h.2, g.2]⟩
  · exact fun c _ _ h => ⟨h.1.smul c, fun i => by rw [map_smul, map_smul, h.2]⟩
  · exact fun k => L.interpolateVec _

end Period

/-! ## Representations and twisted sections -/

variable (M h) in
/-- A continuous representation over E, on an open subgroup fixing E. -/
structure Rep (G : Subgroup (GQp p)) (w : Type) [Fintype w] [DecidableEq w] where
  mat : G →* Matrix w w (M.E h)
  cont : Continuous mat
  fixes (g : G) (a) : g.val • M.incl h a = M.incl h a
  isOpen : IsOpen (G : Set (GQp p))

namespace Rep

variable {G : Subgroup (GQp p)} [Fintype w] [DecidableEq w]
  (W : Rep M h G w)

def Unram : Prop := ∀ g : G, g.val ∈ inertia p → W.mat g = 1

def op (g : G) : (w → M.E h) →ₗ[ℚ_[p]] (w → M.E h) :=
  (W.mat g).mulVecLin.restrictScalars _

lemma op_apply (g x) : W.op g x = W.mat g *ᵥ x := rfl

lemma op_one (x) : W.op 1 x = x := by rw [op_apply, map_one, one_mulVec]

lemma op_mul (g k x) : W.op (g*k) x = W.op g (W.op k x) := by
  rw [op_apply, map_mul, ← mulVec_mulVec, op_apply, op_apply]

lemma op_continuous : Continuous (fun s : G × _ => W.op s.1 s.2) :=
  (W.cont.comp continuous_fst).matrix_mulVec continuous_snd

/-- Fixed vectors. -/
def fixed : Submodule ℚ_[p] (w → M.E h) where
  carrier := {x | ∀ g, W.op g x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c _ hx g := by rw [map_smul, hx g]

lemma mem_fixed (x) : x ∈ W.fixed ↔ ∀ g, W.op g x = x := Iff.rfl

def dual : Rep M h G w where
  mat := {
    toFun g := (W.mat g⁻¹)ᵀ
    map_one' := by simp
    map_mul' g k := by rw [_root_.mul_inv_rev, map_mul, transpose_mul] }
  cont := (W.cont.comp continuous_inv).matrix_transpose
  fixes := W.fixes
  isOpen := W.isOpen

lemma dual_mat (g) : W.dual.mat g = (W.mat g⁻¹)ᵀ := rfl

variable {W} in
lemma Unram.dual (hu : W.Unram) : W.dual.Unram := by
  intro g hg
  rw [dual_mat, hu g⁻¹ ((inertia p).inv_mem hg), transpose_one]

section
variable {R : Type} [CommRing R] [Algebra ℚ_[p] R]

lemma map_dual_dot (f : M.E h →ₐ[ℚ_[p]] R) (g) (x y : w → R) :
    ((W.mat g).map f *ᵥ x) ⬝ᵥ ((W.dual.mat g).map f *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, dual_mat, transpose_map, vecMul_transpose,
    mulVec_mulVec, ← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.map_one,
    one_mulVec] <;> simp

lemma dual_dot (g x y) : W.op g x ⬝ᵥ W.dual.op g y = x ⬝ᵥ y :=
  W.map_dual_dot (AlgHom.id _ _) g x y

end

def res {H : Subgroup (GQp p)} (incl : H ≤ G) (op : IsOpen (H : Set (GQp p))) :
    Rep M h H w where
  mat := W.mat.comp (Subgroup.inclusion incl)
  cont := W.cont.comp (continuous_subtype_val.subtype_mk _)
  fixes g := W.fixes (Subgroup.inclusion incl g)
  isOpen := op

variable {W} in
lemma Unram.res (hu : W.Unram) {H : Subgroup (GQp p)} (incl : H ≤ G)
    (op : IsOpen (H : Set (GQp p))) : (W.res incl op).Unram :=
  fun g hg => hu (Subgroup.inclusion incl g) hg

variable (M h) in
def galC (g : GQp p) : M.C h →ₐ[ℚ_[p]] M.C h :=
  AlgHom.pi (fun i => (MulSemiringAction.toAlgHom _ M.A g).comp (Pi.evalAlgHom _ _ i))

/-- Action on the ambient cycles. -/
def act (g : G) : (w → M.C h) →ₗ[ℚ_[p]] (w → M.C h) :=
  (((W.mat g).map (M.incl h)).mulVecLin.restrictScalars ℚ_[p]).comp (vec (galC M h g.val))

lemma act_apply (g x) : W.act g x = (W.mat g).map (M.incl h) *ᵥ (g.val • x) := rfl

lemma act_continuous [NeZero h] : Continuous (fun s : G × _ => W.act s.1 s.2) :=
  ((W.cont.comp continuous_fst).matrix_map M.isometry_incl.continuous).matrix_mulVec
    ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)

lemma act_dot (g x y) :
    W.act g x ⬝ᵥ W.dual.act g y = g.val • (x ⬝ᵥ y) := by
  rw [act_apply, act_apply, map_dual_dot]
  exact vec_dot (galC M h g.val) x y

lemma act_mul (g k x) : W.act (g*k) x = W.act g (W.act k x) := by
  let f := galC M h g.val
  have em : ((W.mat k).map (M.incl h)).map f = (W.mat k).map (M.incl h) :=
    Matrix.ext fun _ _ => W.fixes g _
  have ex : vec f (k.val • x) = (g*k).val • x := (mul_smul g.val k.val x).symm
  rw [act_apply, act_apply, act_apply]
  change _ = _ *ᵥ vec f (_ *ᵥ (k.val • x))
  rw [vec_mul, em, ex, mulVec_mulVec, map_mul, Matrix.map_mul]

lemma act_sect [NeZero h] (g) {x} (hx : Sect d x) : Sect d (W.act g x) := by
  intro j
  have hs : Sect 0 (fun k => M.incl h (W.mat g j k)) := fun k => M.incl_homogeneous _
  have hy : Sect d (g.val • x) := fun k => (hx k).act _
  have hm := hs.dot hy
  rw [zero_add] at hm
  exact hm

variable (M) in
def inclJ (i : ZMod h) (n : ℕ) : M.E h →ₐ[ℚ_[p]] Jet p n :=
  (jet M i n).comp (M.incl h)

/-- Jet action. -/
def actJ (i : ZMod h) (n : ℕ) (g : G) :
    (w → Jet p n) →ₗ[ℚ_[p]] (w → Jet p n) :=
  (((W.mat g).map (inclJ M i n)).mulVecLin.restrictScalars ℚ_[p]).comp
    (vec (BT.act g.val).toAlgHom)

lemma actJ_apply (i n g x) :
    W.actJ i n g x = (W.mat g).map (inclJ M i n) *ᵥ vec (BT.act g.val).toAlgHom x := rfl

lemma actJ_dot (i n g x y) :
    W.actJ i n g x ⬝ᵥ W.dual.actJ i n g y = BT.act g.val (x ⬝ᵥ y) := by
  rw [actJ_apply, actJ_apply, map_dual_dot, vec_dot]
  rfl

lemma jet_equiv (i n g x) :
    jetVec M i n (W.act g x) = W.actJ i n g (jetVec M i n x) := by
  have he : vec (jet M i n) (g.val • x) =
      vec (BT.act g.val).toAlgHom (vec (jet M i n) x) :=
    funext fun _ => jet_act ..
  rw [act_apply, actJ_apply, jetVec, vec_mul, he]
  rfl

variable [NeZero h] (L : Period M h d)

/-- The twist seen through the period L. -/
def plus : Rep M h G w where
  mat := {
    toFun g := L.alpha g.val • W.mat g
    map_one' := by simp [L.alpha_one]
    map_mul' g k := by
      rw [Subgroup.coe_mul, L.alpha_mul _ _ (W.fixes g), map_mul,
        smul_mul_assoc, mul_smul_comm, mul_smul] }
  cont := (L.alpha_continuous.comp continuous_subtype_val).smul W.cont
  fixes := W.fixes
  isOpen := W.isOpen

lemma plus_mat (g) : (W.plus L).mat g = L.alpha g.val • W.mat g := rfl

lemma plus_op (g x) : (W.plus L).op g x = L.alpha g.val • W.op g x := by
  rw [op_apply, plus_mat, smul_mulVec, op_apply]

lemma period_equiv (g x) :
    W.act g (L.V x) = L.V ((W.plus L).op g x) := by
  have hv : g.val • (L.V x) = L.V (L.alpha g.val • x) :=
    funext fun _ => L.act_put _ _ (W.fixes g _)
  rw [act_apply, hv, plus_op, op_apply, ← mulVec_smul,
    L.V_eq, L.V_eq, vec_mul, mulVec_smul]

lemma cyclo_op (g x) :
    (W.plus (Period.T M h)).op g x = ((cyc p g.val).val : ℚ_[p]) • W.op g x := by
  rw [plus_op, Period.alpha_T, algebraMap_smul]

end Rep
end OAI.NumberTheory.Transcendence.FF.H1
