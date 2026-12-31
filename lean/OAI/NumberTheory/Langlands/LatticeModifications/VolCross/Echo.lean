module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Timbre

/-! # Mixed term reduction -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler

variable {k : Type} [Field k] {X Y Z : Space k} {d : ℕ}

open DirSpace

private lemma square {B : Bool → Space k} (f : ∀ i, B i ⟶ X) :
    IsPullback (wide.proj f false) (wide.proj f true) (f false) (f true) := by
  refine isPullback_of_app ((wide.proj_over ..).trans (wide.proj_over ..).symm) ?_ ?_
  · intro _ x y h g
    refine WidePoint.ext ((x.over false).symm.trans ((congrArg _ h).trans (y.over false)))
      (funext fun i => ?_)
    cases i
    · exact h
    · exact g
  · intro _ x y h
    refine ⟨⟨(f true).app y, Bool.rec x y, ?_⟩, rfl, rfl⟩
    rintro (_|_)
    · exact h
    · rfl

variable {m : ℕ} {E : QC X} {x y : N X}

lemma Timbre.pull (t : Timbre m E x) (f : Y ⟶ X) :
    Timbre m ((QC.pull f).obj E) (see f x) := by
  refine ⟨t.rank.pull f, by rw [← map_pow, t.nil, map_zero], ?_⟩
  have h := t.duet.send (see (Grass.pullback f E 1))
  rw [map_sub, ← see_comp, Grass.pullback_π, see_comp, see_mark, Pic.pull_cls] at h
  exact h

variable [HigherAPI] [ProperAPI] [GLengthExact k]
variable [Grass.API] [PBPushAPI]

lemma Timbre.apply {f : Y ⟶ X} {i : Z ⟶ ProjB E} {q : Z ⟶ Y}
    (t : Timbre m E x) (hm : 0 < m) (hy : ProperDim Y d)
    (hz : ProperDim Z (d+(m-1))) (sq : IsPullback i q (Grass.π E 1) f)
    (a : N Y) (u : ℕ) :
    sage hz (see q a * see i (mark (ProjB.O1 E).cls)^(m-1+u)) =
      (m+u).choose u * sage hy (a * see f x ^ u) := by
  refine moment hm (fun _ _ => sage_proj hy hz t.rank rfl sq _) ?_ a u
  rw [← see_comp, ← sq.w, see_comp, ← map_sub]
  exact t.duet.send _

variable {F : Bool → QC X}

private lemma twice (hm : 0 < m)
    (s : Timbre m (F true) x) (t : Timbre m (F false) y)
    (h : ProperDim X d) (g : ProperDim (DirSpace F) (d+(m-1)+(m-1)))
    (a : N X) (u v : ℕ) :
    sage g (see (π F) a * (mark (O1 F true).cls^(m-1+u)
        * mark (O1 F false).cls^(m-1+v))) =
      (m+u).choose u * (m+v).choose v * sage h (a * x^u * y^v) := by
  let f := Grass.π (F true) 1
  have e (i : Bool) : mark (O1 F i).cls = see (proj F i) (mark (ProjB.O1 (F i)).cls) := by
    rw [see_mark, Pic.pull_cls]
  have sq : IsPullback (proj F false) (proj F true) _ f :=
    square (fun i => Grass.π (F i) 1)
  have w : proj F true ≫ f = π F := wide.proj_over ..
  have r := s.apply hm h (h.proj s.rank) (.id_horiz f) (a*y^v) u
  rw [see_id, see_id] at r
  rw [e true, e false, ← w, see_comp, ← mul_assoc, ← map_pow, ← map_mul,
    t.apply hm (h.proj s.rank) g sq, mul_right_comm (see f a), ← map_pow, ← map_mul,
    r, mul_right_comm a, mul_left_comm, ← mul_assoc]

private lemma twice_deg (hm : 0 < m)
    (s : Timbre m (F true) x) (t : Timbre m (F false) y)
    (h : ProperDim X d)
    {j : ℕ} {A : R X} {a : N X} (hs : Says j A a) (b : Bool → ℕ)
    (hb : j+b true+b false = d) :
    deg _ (monomial F A (fun i => m-1+b i)) =
      (m+b true).choose (b true) * (m+b false).choose (b false) *
        sage h (a * x^b true * y^b false) := by
  have g : ProperDim (DirSpace F) (d+(m-1)+(m-1)) :=
    (h.proj s.rank).proj_bc t.rank (square (fun i => Grass.π (F i) 1))
  rw [← twice hm s t h g, monomial, Fintype.prod_bool]
  symm
  apply Says.top
  rw [show d+(m-1)+(m-1) = j + ((m-1+b true)+(m-1+b false)) by omega]
  exact (hs.pull _).mul (((Says.mark _).pow _).mul ((Says.mark _).pow _))

private lemma twice_piece (hm : 0 < m)
    (s : Timbre m (F true) x) (t : Timbre m (F false) y)
    (p : Piece X d)
    {j : ℕ} {A : R X} {a : N X} (hs : Says j A a) (b : Bool → ℕ)
    (hb : j+b true+b false = d) :
    deg _ (bc (pullback F p.f) (monomial F A (fun i => m-1+b i))) =
      (m+b true).choose (b true) * (m+b false).choose (b false) *
        sage p.good (see p.f (a * x^b true * y^b false)) := by
  rw [monomial_bc]
  simp only [map_mul, map_pow]
  exact twice_deg (F := fun i => (QC.pull p.f).obj (F i)) hm (s.pull _) (t.pull _)
    p.good (hs.pull _) b hb

lemma mixed_eq (hm : 0 < m)
    (s : Timbre m (F true) x) (t : Timbre m (F false) y)
    (C : Cycle X d) {H : R X} {a : N X} (hs : Says 1 H a)
    (j : ℕ) (b : Bool → ℕ) (hb : j+b true+b false = d) :
    mixed F C (fun _ => m) H j b =
      (m+b true).choose (b true) * (m+b false).choose (b false) *
        tally C (Vol.dp j a * x^b true * y^b false) := by
  rw [mixed, ← Vol.map_dp]
  change dirIntegral F C (monomial F _ _) = _
  unfold dirIntegral
  induction C with
  | nil => simp [tally_nil]
  | cons p C ih =>
    rw [List.map_cons, List.sum_cons, LinearMap.add_apply, ih, tally_cons, mul_add,
      LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      twice_piece hm s t p (hs.dp j) b hb, smul_eq_mul, mul_left_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross

end
end

/-! # Explicit two-dimensional moment expansion -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler

variable {k : Type} [Field k] {X Y Z : Space k} {d : ℕ}

open Vol Finset

/-- RHS of vol:explicit with final factor g. -/
def explicitSum (m : ℕ) (c j : ℝ) (g : ℕ → ℕ → ℝ) : ℝ :=
  c^m * ∑ u ∈ range (m+1), ∑ v ∈ range (m+1),
    c^u * dp (2*m+u+v) j * (m+u).choose u * (m+v).choose v * g u v

def weights (c : ℝ) : Bool → ℝ
  | true => c⁻¹
  | false => 1

variable {m : ℕ}

private lemma wires (f : ℕ → ℕ → ℝ)
    (h : ∀ u v, m < u ∨ m < v → f u v = 0) :
    ∑ q ∈ range (2*m+1), ∑ b ∈ (univ : Finset Bool).piAntidiag q, f (b true) (b false) =
      ∑ u ∈ range (m+1), ∑ v ∈ range (m+1), f u v := by
  rw [sum_sigma', ← sum_product']
  refine sum_bij_ne_zero (fun x _ _ => (x.2 true, x.2 false)) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · rintro ⟨q, b⟩ _ ne
    rw [mem_product]
    have : ¬ (m < b true ∨ m < b false) := fun g => ne (h _ _ g)
    simp only [mem_range]
    omega
  · rintro ⟨q, b⟩ hb _ ⟨r, v⟩ hv _ e
    have hb := (mem_piAntidiag.mp (mem_sigma.mp hb).2).1
    have hv := (mem_piAntidiag.mp (mem_sigma.mp hv).2).1
    dsimp only at hb hv e
    have : b = v := funext (by rintro (_|_); exact (Prod.mk.inj e).2; exact (Prod.mk.inj e).1)
    subst b q r
    rfl
  · rintro ⟨u, v⟩ h' ne
    simp only [mem_product, mem_range] at h'
    exact ⟨⟨u+v, Bool.rec v u⟩, mem_sigma.mpr
      ⟨mem_range.mpr (show u+v < 2*m+1 by omega), mem_piAntidiag.mpr
        ⟨Fintype.sum_bool _, fun _ _ => mem_univ _⟩⟩, ne, rfl⟩

private lemma from_expansion {c j : ℝ}
    {M : ℕ → (Bool → ℕ) → ℝ} {f : ℕ → ℕ → ℝ}
    (h : ∀ n b, n + b true + b false = 2*m →
      M n b = (m + b true).choose (b true) * (m + b false).choose (b false) *
        f (b true) (b false))
    (z : ∀ u v, m < u ∨ m < v → f u v = 0) :
    expansion (fun _ => m) (2*m) (weights c) M j =
      explicitSum m c j f := by
  rw [explicitSum, ← wires, expansion, mul_sum]
  · refine sum_congr rfl fun q hq => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    replace hq := mem_range.mp hq
    replace hb := (mem_piAntidiag.mp hb).1
    rw [Fintype.sum_bool] at hb
    subst q
    rw [h _ _ (by omega), smul_eq_mul, Fintype.prod_bool, Fintype.sum_bool,
      weights, weights, inv_inv, inv_one, one_pow, pow_add,
      ← two_mul, ← add_assoc]
    ring
  · intro u v e
    rw [z u v e, mul_zero]

lemma past {A : Type*} [CommRing A] {x : A} (nil : x^(m+1) = 0) {n : ℕ} (lt : m < n) :
    x^n = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n from lt)
  rw [pow_add, nil, zero_mul]

def noteValue {A : Type*} [CommRing A] [Algebra ℝ A]
    (m : ℕ) (a x y : A) (u v : ℕ) : A :=
  dp (2*m-u-v) a * x^u * y^v

lemma explicitCongr {c j : ℝ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ u v, u ≤ m → v ≤ m → f u v = g u v) :
    explicitSum m c j f = explicitSum m c j g := by
  unfold explicitSum
  exact congrArg _ (sum_congr rfl fun u hu => sum_congr rfl fun v hv => by
    rw [h u v (Nat.le_of_lt_succ (mem_range.mp hu)) (Nat.le_of_lt_succ (mem_range.mp hv))])

variable [HigherAPI] [ProperAPI] [GLengthExact k]
variable [Grass.API] [PBPushAPI]

lemma plane {F : Bool → QC X} {x y : N X}
    (hm : 0 < m) (s : Timbre m (F true) x) (t : Timbre m (F false) y)
    (C : Cycle X (2*m)) {H : R X} {a : N X} (hs : Says 1 H a)
    {c j : ℝ} (hc : 0 < c) (hj : 0 ≤ j) {g : ℕ → ℕ → ℝ}
    (notes : ∀ u v, u ≤ m → v ≤ m → tally C (noteValue m a x y u v) = g u v) :
    volume F C (fun _ => m) H (weights c) j = explicitSum m c j g := by
  have mem : H ∈ I X := by simpa only [pow_one] using hs.mem
  have w (i : Bool) : 0 < weights c i := by
    cases i
    · exact zero_lt_one
    · exact inv_pos_of_pos hc
  have r (i : Bool) : (F i).HasRank m := by cases i; exact t.rank; exact s.rank
  rw [(formula C r (fun _ => hm) mem w).expansion_eq j hj]
  refine (from_expansion ?_ ?_).trans (explicitCongr notes)
  · intro n b e
    rw [mixed_eq hm s t _ hs _ _ e, noteValue, show 2*m-b true-b false = n by omega]
  · rintro u v (lt|lt)
    · rw [noteValue, past s.nil lt, mul_zero, zero_mul, map_zero]
    · rw [noteValue, past t.nil lt, mul_zero, map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross

end
end

/-!
# Exceptional moment calculation

Throughout these lemmas x = A, y = −B, z = −c₁(S); in particular z+x
is minus the exceptional class.
-/

@[expose] public section
noncomputable section
open Finset
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open Vol

/-- Last factor in vol:explicit with λ = a and μ = b. -/
def plain (m : ℕ) (a b : ℝ) (u v : ℕ) : ℝ :=
  dp (m-u) a * dp (m-v) b

/-- Amount to subtract in vol:cross. -/
def correction (m : ℕ) (a b t : ℝ) (u v : ℕ) : ℝ :=
  if u+v ≤ m then (-1)^v * dp m t * dp (m-u-v) (a-b+t) else 0

def bent (m : ℕ) (a b t : ℝ) (u v : ℕ) : ℝ :=
  plain m a b u v - correction m a b t u v

variable {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
  {x y z : R} {p : R →ₗ[ℝ] ℝ} {m u v : ℕ}

lemma binomial (hx : x^(m+1) = 0) (hy : y^(m+1) = 0) (hu : u ≤ m) (hv : v ≤ m) (a b : ℝ) :
    noteValue m (a • x + b • y) x y u v =
      plain m a b u v • (x^m * y^m) := by
  let n := 2*m-u-v
  rw [noteValue, dp_add, sum_mul, sum_mul]
  calc
    _ = ∑ i ∈ range (n+1), (dp i a * dp (n-i) b) • (x^(i+u) * y^(n-i+v)) := by
      refine sum_congr rfl fun _ _ => ?_
      rw [dp_smul, dp_smul, smul_mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        mul_right_comm (x^_), mul_assoc, pow_add, pow_add]
    _ = _ := by
      rw [sum_eq_single_of_mem (m-u) (mem_range.mpr (by omega))]
      · rw [show n-(m-u) = m-v by omega, Nat.sub_add_cancel hu, Nat.sub_add_cancel hv]
        rfl
      intro i hi ne
      rw [mem_range] at hi
      rcases ne.lt_or_gt with _|_
      · rw [past hy (by omega), mul_zero, smul_zero]
      · rw [past hx (by omega), zero_mul, smul_zero]

lemma note_plain (hx : x^(m+1) = 0) (hy : y^(m+1) = 0) (hu : u ≤ m) (hv : v ≤ m)
    (hn : p (x^m * y^m) = 1) (a b : ℝ) :
    p (noteValue m (a • x + b • y) x y u v) = plain m a b u v := by
  rw [binomial hx hy hu hv, map_smul, hn, smul_eq_mul, mul_one]

omit [Algebra ℝ R] in
private lemma topple (hm : 0 < m) (hx : x^(m+1) = 0) : x^m * (-x)^m = 0 := by
  rw [← neg_one_mul x, mul_pow, mul_left_comm, ← pow_add, past hx (by omega), mul_zero]

private lemma cancelled (hm : 0 < m) (hx : x^(m+1) = 0)
    (hu : u ≤ m) (hv : v ≤ m) (a b : ℝ) :
    noteValue m (a • x + b • (-x)) x (-x) u v = 0 := by
  have hy : (-x)^(m+1) = 0 := by rw [← neg_one_mul x, mul_pow, hx, mul_zero]
  rw [binomial hx hy hu hv, topple hm hx, smul_zero]

private lemma overlap (hx : x^(m+1) = 0) (hz : z^(m+1) = 0) (a b t : ℝ) :
    noteValue m (a • x + b • (-x) + t • (z+x)) x (-x) u v =
      correction m a b t u v • (x^m * z^m) := by
  have e : a • x + b • (-x) + t • (z+x) = (a-b+t) • x + t • z := by
    rw [add_smul, sub_smul, smul_neg, smul_add]
    ring
  calc
    _ = ((-1 : ℝ)^v) • noteValue m ((a-b+t) • x + t • z) x z (u+v) 0 := by
      rw [e, noteValue, noteValue, pow_zero, mul_one, Nat.sub_zero, Nat.sub_sub, pow_add,
        show -x = (-1 : ℝ) • x from (neg_one_smul ..).symm,
        smul_pow, mul_smul_comm, mul_assoc]
    _ = _ := by
      rw [correction]
      split
      · rename_i le
        rw [binomial hx hz le (Nat.zero_le _), smul_smul, plain, Nat.sub_zero, Nat.sub_sub,
          mul_comm (dp _ (a-b+t)), ← mul_assoc]
      · rw [zero_smul, noteValue, past hx (by omega), mul_zero, zero_mul, smul_zero]

private lemma delta (m : ℕ) (H E x y : R) (t : ℝ) (u v : ℕ) :
    noteValue m (H + t • E) x y u v - noteValue m H x y u v =
      (((2*m-u-v).factorial : ℝ)⁻¹ * t) •
        ((x^u * y^v * seg (2*m-u-v) (H + t • E) H) * E) := by
  rw [noteValue, noteValue, ← sub_mul, ← sub_mul, dp, dp, ← smul_sub,
    ← seg_mul, add_sub_cancel_left, mul_smul_comm, smul_smul,
    smul_mul_assoc, smul_mul_assoc]
  rw [mul_assoc (x^u * _), mul_assoc _ (x^u), mul_comm _ (x^u * _)]

lemma note_safe (cut : ∀ w, p (w * (z+x)) = 0)
    (a b t : ℝ) :
    p (noteValue m (a • x + b • y + t • (z+x)) x y u v) =
      p (noteValue m (a • x + b • y) x y u v) := by
  rw [← sub_eq_zero, ← map_sub, delta, map_smul, cut, smul_zero]

/-- Exceptional data on G. e is degree on E. -/
structure Echo (m : ℕ) (p : R →ₗ[ℝ] ℝ) (x y z : R)
    (f : R →ₐ[ℝ] S) (e : S →ₗ[ℝ] ℝ) : Prop where
  pos : 0 < m
  nil : x^(m+1) = 0
  duet : Duet m y z
  exc (w : R) : p (w * (z+x)) = -e (f w)
  meet : f y = -f x
  unit : e (f (x^m * z^(m-1))) = 1

namespace Echo

variable {f : R →ₐ[ℝ] S} {e : S →ₗ[ℝ] ℝ} (h : Echo m p x y z f e)
include h

lemma replace (a b t : ℝ) :
    p (noteValue m (a • x + b • y + t • (z+x)) x y u v) -
      p (noteValue m (a • x + b • y) x y u v) =
    p (noteValue m (a • x + b • (-x) + t • (z+x)) x (-x) u v) -
      p (noteValue m (a • x + b • (-x)) x (-x) u v) := by
  rw [← map_sub, ← map_sub, delta, delta, map_smul, map_smul, h.exc, h.exc]
  simp only [map_mul, map_pow, map_seg, map_add, map_smul, map_neg, h.meet]

lemma shifted {a : R} (ha : f a = f x) :
    p (a^m * z^m) - p (a^m * (-x)^m) = -1 := by
  have g : x^m * seg m z (-x) = x^m * z^(m-1) := by
    cases m with
    | zero => exact absurd h.pos (lt_irrefl _)
    | succ m =>
      rw [seg_step, mul_add, ← mul_assoc _ (-x), mul_neg, ← pow_succ, h.nil, neg_zero,
        zero_mul, add_zero, Nat.add_sub_cancel]
  rw [← map_sub, ← mul_sub, ← seg_mul, sub_neg_eq_add, ← mul_assoc,
    h.exc, map_mul, map_pow, ha, ← map_pow, ← map_mul, g, h.unit]

lemma shifted_one : p (x^m * z^m) = -1 := by
  simpa only [topple h.pos h.nil, map_zero, sub_zero] using h.shifted (a := x) rfl

lemma norm : p (x^m * y^m) = 1 := by
  have g : (-y)^m * z^m = 0 := by
    rw [← neg_one_mul y, mul_pow, mul_assoc, h.duet.both, mul_zero]
  have a := h.shifted (a := -y) (by rw [map_neg, h.meet, neg_neg])
  rw [g, map_zero, zero_sub, neg_inj, ← mul_pow, neg_mul_neg, mul_pow, mul_comm] at a
  exact a

lemma note_bent (hu : u ≤ m) (hv : v ≤ m) (a b t : ℝ) :
    p (noteValue m (a • x + b • y + t • (z+x)) x y u v) = bent m a b t u v := by
  have d := h.replace (u := u) (v := v) a b t
  rw [note_plain h.nil h.duet.left hu hv h.norm, cancelled h.pos h.nil hu hv, map_zero,
    sub_zero, overlap h.nil h.duet.right, map_smul, h.shifted_one,
    smul_eq_mul, mul_neg_one, sub_eq_iff_eq_add'] at d
  exact d

end Echo

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
