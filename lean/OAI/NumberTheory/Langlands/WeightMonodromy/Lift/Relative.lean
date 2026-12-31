module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Center
public import OAI.ArithmeticGeometry.Langlands.FF.ThetaLog

/-!
# Families of periods

`S.Good f` for a family of periods means it comes from the relative
period ring over the algebra `S.R`. This condition behaves well under
ring operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF

variable {p : ℕ} [Fact p.Prime]

namespace Family

variable [Theory] {Y : Type} [Nonempty Y]
variable (S : Family p Y) (I : Region)

local notation "K" => Tilt p (Cp p)
local notation "M" => Bt p (Cp p)

abbrev Period := Bt p S.R I

/-- Pointwise evaluation. -/
def atPt (y : Y) : S.Period I →ₐ[ℚ_[p]] M I :=
  B.map p I (S.evalTilt y) (fun _ => S.norm_evalTilt _ y)

variable {S I} {J : Region}

lemma atPt_res (h : J ≤ I) (x : S.Period I) (y : Y) :
    S.atPt _ y (B.res p _ h x) = B.res p _ h (S.atPt _ y x) :=
  B.map_res _

lemma norm_atPt_le [I.IsBounded] (x : S.Period I) (y : Y) : ‖S.atPt _ y x‖ ≤ ‖x‖ :=
  (B.norm_le_iff ..).mpr fun _ hs => (B.gauss_map_le hs x).trans (B.gauss_le_norm _ hs)

lemma theta_atPt [Theta] [Perfectoid p S.R] (x : S.Period .unit) (y : Y) :
    theta p _ (S.atPt _ y x) = theta p _ x y := by
  let e : S.R →ₐ[ℚ_[p]] Cp p := { R.eval y with commutes' := fun _ => rfl }
  suffices h : (theta p _).comp (S.atPt _ y) = e.comp (theta p _) from DFunLike.congr_fun h x
  apply B.algHom_ext
  · rw [AlgHom.coe_comp]; exact continuous_theta.comp B.continuous_map
  · rw [AlgHom.coe_comp]; exact (R.continuous_eval y).comp continuous_theta
  · intro a ha
    rw [AlgHom.comp_apply, AlgHom.comp_apply, atPt, B.map_teich a ha, theta_teich, theta_teich]
    rfl

section Vertical
variable (S I) [S.Full]

/-- Vertical map. -/
def vert : M I →ₐ[ℚ_[p]] S.Period I :=
  B.map p I (algebraMap K _) (fun _ => (norm_algebraMap' _ _).le)

omit [Theory] in
lemma eval_algebraMap (y : Y) (x : K) : S.evalTilt y (algebraMap K _ x) = x :=
  Tilt.ext fun _ => rfl

lemma atPt_vert (x : M I) (y : Y) : S.atPt I y (S.vert I x) = x := by
  rw [atPt, vert, B.map_map]
  exact B.map_eq_id (S.eval_algebraMap y) _

lemma vert_t : S.vert I (t p (Cp p) I) = t p S.R I := by
  rw [vert, ← logTeich_eps, B.map_logTeich eps_near, eps_cp]
  rfl

lemma atPt_t (y : Y) : S.atPt I y (t p S.R I) = t p (Cp p) I := by
  rw [← vert_t, atPt_vert]

end Vertical

variable (S) in
/-- A family of horizontal twists. -/
structure Path where
  g : Y → Twist p
  ok : S.FlatGood (fun y => (g y).hom)

namespace Path

variable (u : S.Path) (I)

def flat : K →+* Tilt p S.R := u.ok.map

omit [Theory] in
lemma eval_flat (x : K) (y : Y) : S.evalTilt y (u.flat x) = (u.g y).hom x :=
  u.ok.eval ..

omit [Theory] in
lemma norm_flat (x : K) : ‖u.flat x‖ = ‖x‖ := by
  simp [S.tilt_norm_eq, eval_flat]

/-- Horizontal map. -/
def hor : M I →ₐ[ℚ_[p]] S.Period I :=
  B.map p I u.flat (fun _ => (u.norm_flat _).le)

lemma atPt_hor (x : M I) (y : Y) : S.atPt I y (u.hor I x) = (u.g y).mapB I x :=
  B.transport_transport (fun _ => u.eval_flat ..) _

end Path

variable (S) in
/-- Coming from the relative period ring. -/
def Good (f : Y → M I) : Prop := ∃ x, ∀ y, S.atPt _ y x = f y

lemma good_const [S.Full] (x : M I) : S.Good (fun _ => x) :=
  ⟨_, S.atPt_vert _ x⟩

lemma Path.good (u : S.Path) (x : M I) : S.Good (fun y => (u.g y).mapB I x) :=
  ⟨_, u.atPt_hor _ x⟩

variable {f g : Y → Bt p (Cp p) I}

lemma Good.congr (hf : S.Good f) (e : ∀ y, f y = g y) : S.Good g := funext e ▸ hf

lemma Good.bound [I.IsBounded] (hf : S.Good f) :
    ∃ r ≥ (0 : ℝ), ∀ y, ‖f y‖ ≤ r := by
  obtain ⟨x, hx⟩ := hf
  exact ⟨‖x‖, norm_nonneg _, fun y => hx y ▸ norm_atPt_le x y⟩

lemma Good.res (hf : S.Good f) (h : J ≤ I) : S.Good (fun y => B.res p _ h (f y)) := by
  obtain ⟨x, hx⟩ := hf
  exact ⟨_, fun y => (atPt_res h x y).trans (by rw [hx])⟩

variable (S I) in
def goodSub : Subring (Y → M I) :=
  (RingHom.pi fun y => (S.atPt I y).toRingHom).range

lemma good_iff : S.Good f ↔ f ∈ S.goodSub I :=
  ⟨fun ⟨_, h⟩ => ⟨_, funext h⟩, fun ⟨_, h⟩ => ⟨_, congrFun h⟩⟩

lemma Good.add (hf : S.Good f) (hg : S.Good g) : S.Good (fun y => f y + g y) :=
  good_iff.mpr ((S.goodSub I).add_mem (good_iff.mp hf) (good_iff.mp hg))

lemma Good.sub (hf : S.Good f) (hg : S.Good g) : S.Good (fun y => f y - g y) :=
  good_iff.mpr ((S.goodSub I).sub_mem (good_iff.mp hf) (good_iff.mp hg))

lemma Good.mul (hf : S.Good f) (hg : S.Good g) : S.Good (fun y => f y * g y) :=
  good_iff.mpr ((S.goodSub I).mul_mem (good_iff.mp hf) (good_iff.mp hg))

lemma Good.pow (hf : S.Good f) (n : ℕ) : S.Good (fun y => f y ^ n) :=
  good_iff.mpr ((S.goodSub I).pow_mem (good_iff.mp hf) n)

lemma good_sum {ι : Type*} (s : Finset ι) (v : ι → Y → M I) (h : ∀ i ∈ s, S.Good (v i)) :
    S.Good (fun y => ∑ i ∈ s, v i y) :=
  (good_iff.mpr ((S.goodSub I).sum_mem fun i hi => good_iff.mp (h i hi))).congr
    fun _ => Finset.sum_apply ..

open scoped Classical

lemma Part.good_one {ι : Type} {key : Y → ι} (hk : S.Part key) (i : ι) :
    S.Good (fun y => if key y = i then (1 : M I) else 0) := by
  let k (y : Y) : K := if key y = i then 1 else 0
  have h (n : ℕ) : (fun y => (k y).val n) ∈ S.sub := by
    convert hk i using 1
    ext y
    by_cases e : key y = i <;> simp [k, e]
  have hn : ‖S.mkTilt k h‖ ≤ 1 := by
    rw [S.tilt_norm_eq]
    refine ciSup_le fun y => ?_
    rw [S.eval_mkTilt]
    by_cases e : key y = i <;> simp [k, e]
  refine ⟨B.teich p I (S.mkTilt k h), fun y => ?_⟩
  rw [atPt, B.map_teich _ (fun _ => hn), S.eval_mkTilt]
  by_cases e : key y = i <;> simp [k, e]

lemma Part.good [S.Full] {ι : Type} [Finite ι] {key : Y → ι} (hk : S.Part key)
    (v : ι → M I) : S.Good (fun y => v (key y)) := by
  let := Fintype.ofFinite ι
  exact (good_sum Finset.univ _ (fun i _ => (hk.good_one i).mul (good_const (v i)))).congr
    (by simp)

end Family

/-!
## Powers of the two-parameter ideal

A recursive form on families. The vertical parameter is the usual `t`.
We also use an explicit ideal on the relative period ring, generated by
the monomials.
-/

variable [Theory] {Y : Type} [Nonempty Y]

local notation "s" => t p (Cp p) Region.unit

namespace Family

variable (S : Family p Y) (u : Y → Circle p)

/-- Joint vanishing order. -/
def Joint : ℕ → (Y → Circle p) → Prop
  | 0, f => S.Good f
  | n+1, f => ∃ a b, S.Good a ∧ Joint n b ∧
      ∀ y, f y = u y ^ (n+1) * a y + s * b y

variable {S u} {n : ℕ} {f g : Y → Circle p}

lemma Joint.congr (hf : S.Joint u n f) (e : ∀ y, f y = g y) : S.Joint u n g :=
  funext e ▸ hf

lemma Joint.step (hf : S.Joint u (n+1) f) :
    ∃ a b, S.Good a ∧ S.Joint u n b ∧
      ∀ y, f y = u y ^ (n+1) * a y + s * b y :=
  hf

lemma Joint.add (hf : S.Joint u n f) (hg : S.Joint u n g) :
    S.Joint u n (fun y => f y + g y) := by
  induction n generalizing f g with
  | zero => exact Good.add hf hg
  | succ n ih =>
    obtain ⟨_, _, ha, hb, h⟩ := hf.step
    obtain ⟨_, _, ka, kb, k⟩ := hg.step
    exact ⟨_, _, ha.add ka, ih hb kb, fun y => by simp only [h, k]; ring⟩

lemma Joint.mul (hf : S.Joint u n f) (hg : S.Good g) :
    S.Joint u n (fun y => f y * g y) := by
  induction n generalizing f with
  | zero => exact Good.mul hf hg
  | succ n ih =>
    obtain ⟨_, _, ha, hb, h⟩ := hf.step
    exact ⟨_, _, ha.mul hg, ih hb, fun y => by simp only [h]; ring⟩

lemma Joint.mono {v : Y → Circle p} (hf : S.Joint u n f)
    (hg : S.Good g) (h : ∀ y, u y = v y * g y) : S.Joint v n f := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    obtain ⟨_, _, ha, hb, k⟩ := hf.step
    exact ⟨_, _, (hg.pow (n+1)).mul ha, ih hb, fun y => by rw [k, h, mul_pow, mul_assoc]⟩

variable [S.Full]

lemma joint_zero : S.Joint u n (fun _ => 0) := by
  induction n with
  | zero => exact good_const 0
  | succ n ih => exact ⟨_, _, good_const 0, ih, by simp⟩

lemma joint_sum {ι : Type*} (t : Finset ι) (v : ι → Y → Circle p)
    (h : ∀ i ∈ t, S.Joint u n (v i)) :
    S.Joint u n (fun y => ∑ i ∈ t, v i y) := by
  have hh : S.Joint u n (∑ i ∈ t, v i) :=
    Finset.sum_induction _ _ (fun _ _ => Joint.add) joint_zero h
  exact hh.congr fun _ => Finset.sum_apply ..

lemma joint_u : S.Joint u n (fun y => u y ^ n) := by
  cases n
  · simp only [pow_zero]; exact good_const 1
  · exact ⟨_, _, good_const 1, joint_zero, by simp⟩

lemma joint_monomial {i : ℕ} (hi : i ≤ n) :
    S.Joint u n (fun y => s^(n-i) * u y ^ i) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    simpa using joint_u (u := u) (S := S) (n := 0)
  | succ n ih =>
    rcases hi.eq_or_lt with rfl|h
    · simpa using joint_u (u := u) (S := S) (n := n+1)
    · refine ⟨_, _, good_const 0, ih (by omega), fun y => ?_⟩
      simp [show n+1-i = n-i+1 by omega, pow_succ', mul_assoc]

namespace Path

variable (pnt : S.Path) (n)

omit [S.Full] in
def param (y : Y) := (pnt.g y).mapB _ s

omit [S.Full] in
lemma good_param : S.Good pnt.param := pnt.good _

def ideal : Ideal (S.Period .unit) :=
  Ideal.span ((fun i => S.vert _ s ^ (n-i) * pnt.hor _ s ^ i) '' Set.Iic n)

lemma mem_ideal (i : ℕ) (hi : i ≤ n) :
    S.vert _ s ^ (n-i) * pnt.hor _ s ^ i ∈ pnt.ideal n :=
  Ideal.subset_span ⟨i, hi, rfl⟩

lemma joint_of_mem {x} (hx : x ∈ pnt.ideal n) :
    S.Joint pnt.param n (fun y => S.atPt .unit y x) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, hi, rfl⟩ := h
    simp only [map_mul, map_pow, atPt_vert, atPt_hor]
    exact joint_monomial hi
  | zero =>
    simp only [map_zero]
    exact joint_zero
  | add _ _ _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | smul a _ _ h =>
    exact (h.mul ⟨a, fun _ => rfl⟩).congr (by simp [smul_eq_mul, mul_comm])

/-- Nilpotent test criterion. -/
lemma joint_test (x : S.Period .unit)
    (test : ∀ {B : Type} [CommRing B] (r : S.Period .unit →+* B),
      (∀ i ≤ n, r (S.vert _ s) ^ (n-i) * r (pnt.hor _ s) ^ i = 0) → r x = 0) :
    S.Joint pnt.param n (fun y => S.atPt .unit y x) := by
  apply joint_of_mem
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine test _ fun i hi => ?_
  rw [← map_pow, ← map_pow (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_ideal _ _ i hi

end Path
end Family
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
