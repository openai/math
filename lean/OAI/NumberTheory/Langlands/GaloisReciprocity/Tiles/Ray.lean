module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage

/-!
# Accuracy of prime readings

Exact rays have prescribed dot product on an edge. For pixel
representatives we give an approximate statement with a single
log-amplitude cost for each endpoint.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Real

namespace Mission
variable (M : Mission)

/-- Values at powers in normalization of weight d. -/
def value (d : ℕ) (p : Nat.Primes) (j : ℕ) : ℝ :=
  exp (d * (j * log p.val)) * M.scalar p j

@[simp] lemma value_zero (p : Nat.Primes) (j : ℕ) :
    M.value 0 p j = M.scalar p j := by simp [value]

lemma of_value_ne {d : ℕ} {p : Nat.Primes} {j : ℕ} (h : M.value d p j ≠ 0) :
    M.good p ∧ M.trace p j ≠ 0 := by
  by_cases hp : M.good p
  · simp [value, scalar, hp] at h; exact ⟨hp, h⟩
  · simp [value, scalar, hp] at h

def offset (d : ℕ) : ℝ := M.C + 2 * d + 1

def constant (d : ℕ) : ℝ := M.offset d + 2 * M.r

/-- Log amplitude cost for the band. -/
def load (d : ℕ) (b : Band) : ℝ := M.constant d + d * |b.t|

lemma one_le_offset (d : ℕ) : 1 ≤ M.offset d := by
  unfold offset; linarith [Nat.cast_nonneg (α := ℝ) M.C, Nat.cast_nonneg (α := ℝ) d]

lemma offset_le (d : ℕ) : M.offset d ≤ M.constant d :=
  le_add_of_nonneg_right (by positivity)

lemma one_le_constant (d : ℕ) : 1 ≤ M.constant d :=
  (M.one_le_offset d).trans (M.offset_le d)

lemma constant_le (d : ℕ) (b : Band) : M.constant d ≤ M.load d b :=
  le_add_of_nonneg_right (by positivity)

lemma one_le_load (d : ℕ) (b : Band) : 1 ≤ M.load d b :=
  (M.one_le_constant d).trans (M.constant_le d b)

@[simp] lemma load_zero (b : Band) : M.load 0 b = M.constant 0 := by simp [load]

end Mission

lemma disp_time {K : Sky} (z : K.Z) (p : Nat.Primes) (j : ℕ) (k : K.G) :
    (z * K.disp p j k).1.toAdd = z.1.toAdd + j * log p.val := by
  simp [Sky.disp]

namespace Stage

lemma abs_tune (s : Side) (d : ℕ) : |tune s d| = d := by
  cases s <;> simp [tune]

lemma tune_time_le (s : Side) (d : ℕ) {b : Band} (g : b.Good) {t : ℝ} (ht : t ∈ b.times) :
    tune s d * t ≤ d + tune s d * b.t := by
  have h : |t - b.t| ≤ 1 := by
    rw [abs_of_pos (sub_pos.mpr ht.1)]
    linarith [g.ws, ht.2]
  rw [← sub_le_iff_le_add, ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_tune]
  exact mul_le_of_le_one_right (by positivity) h

private lemma exp_gap {x y u : ℝ} (hx : x ≤ u) (hy : y ≤ u) :
    |exp x - exp y| ≤ exp u * |x-y| := by
  have step {x y : ℝ} (hx : x ≤ u) : exp x - exp y ≤ exp u * |x-y| := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add, add_sub_cancel] at this
    calc
      _ ≤ exp x * (x-y) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg (exp_le_exp.mpr hx) (le_abs_self _) (exp_pos x).le
                 (abs_nonneg _)
  rw [abs_sub_le_iff]
  exact ⟨step hx, by rw [abs_sub_comm x]; exact step hy⟩

private lemma abs_gap {a a' b b' : ℝ} :
    |a*b - a'*b'| ≤ |a| * |b-b'| + |a-a'| * |b'| := by
  simpa [← mul_sub, ← sub_mul, abs_mul] using abs_sub_le (a*b) (a*b') (a'*b')

variable {M : Mission} {L : Stage M}

lemma offset_le_load (s : Side) (d : ℕ) (b : Band) :
    M.offset d + tune s d * b.t ≤ M.load d b :=
  add_le_add (M.offset_le _) ((le_abs_self _).trans (by rw [abs_mul, abs_tune]))

namespace Valid

variable {P : ℝ} (h : L.Valid P)
include h

lemma plus {d} {p} {j} (hj : 0 < j) (hn : M.value d p j ≠ 0) :
    (L.K.frob p) ^ j ∈ L.D.H :=
  h.active p (M.of_value_ne hn).1 j hj (M.of_value_ne hn).2

lemma ray_level (s : Side) (d : ℕ) {b : Band} (g : b.Good) {z : L.K.Z}
    (hz : z ∈ b.support L.D) (i) :
    |L.ray s d z i| ≤ exp (M.offset d + tune s d * b.t) := by
  rw [ray, abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp (d + tune s d * b.t) * exp M.C :=
      mul_le_mul (exp_le_exp.mpr (tune_time_le s d g hz.1))
        ((h.bounds _ hz.2 i).trans (by linarith [add_one_le_exp M.C])) (abs_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp, Mission.offset]
      linarith [Nat.cast_nonneg (α := ℝ) d]

lemma dir_level (s : Side) (d : ℕ) {b : Band} (g : b.Good) (j : L.pane s b) (i) :
    |L.dir s b d j i| ≤ exp (M.offset d + tune s d * b.t) :=
  h.ray_level s d g ((h.resolves s g).rep_mem j) i

lemma dir_le (s : Side) (d : ℕ) {b : Band} (g : b.Good) (j : L.pane s b) (i) :
    |L.dir s b d j i| ≤ exp (M.load d b) :=
  (h.dir_level s d g j i).trans (exp_le_exp.mpr (offset_le_load s d b))

lemma mem_support {s : Side} {b : Band} (g : b.Good) {j : L.pane s b} {z : L.K.Z}
    (hz : ((L.pix s b).shape j).thick z ≠ 0) : z ∈ b.support L.D :=
  Band.mem_support ((h.resolves s g).supported j z hz)

lemma dir_err (d : ℕ) {s : Side} {b : Band} (g : b.Good) {j : L.pane s b} {z : L.K.Z}
    (hz : ((L.pix s b).shape j).thick z ≠ 0) (i) :
    |L.dir s b d j i - L.ray s d z i| ≤ exp (M.offset d + tune s d * b.t - P) := by
  have r := h.resolves s g
  have z₁ := tune_time_le s d g (h.mem_support g hz).1
  have z₂ := tune_time_le s d g (r.rep_mem j).1
  rw [abs_sub_comm, dir, ray, ray]
  let T := d + tune s d * b.t
  refine abs_gap.trans ?_
  calc
    _ ≤ exp T * exp (-P) + (exp T * (d * exp (-P))) * M.C := by
      apply add_le_add
      · rw [abs_of_pos (exp_pos _)]
        exact mul_le_mul (exp_le_exp.mpr z₁) (r.err j hz i) (abs_nonneg _) (exp_pos _).le
      · refine mul_le_mul ((exp_gap z₁ z₂).trans ?_) (h.bounds _ (r.rep_mem j).2 i)
          (abs_nonneg _) (by positivity)
        rw [← mul_sub, abs_mul, abs_tune]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (r.time j hz) (by positivity)) (exp_pos _).le
    _ = exp (T - P) * (d * M.C + 1) := by rw [sub_eq_add_neg, exp_add T (-P)]; ring
    _ ≤ exp (T - P) * (exp d * exp M.C) := by
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      refine le_trans ?_ (mul_le_mul (add_one_le_exp _) (add_one_le_exp _)
        (by positivity) (exp_pos _).le)
      linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) M.C]
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp, Mission.offset]
      dsimp [T]
      linarith

lemma ray_exact (d : ℕ) {p : Nat.Primes} {j : ℕ} (hp : M.good p) (hj : 0 < j)
    {x y : L.K.Z} (hx : x.2 ∈ L.D.H) (hy : y.2 ∈ L.D.H)
    (e : Joins L.K ⟨p,j,.low⟩ x y) :
    L.ray .high d y ⬝ᵥ L.ray .low d x = M.value d p j := by
  obtain ⟨k,rfl⟩ := e
  rw [Mission.value, Mission.scalar, ite_eq_left hp, ← h.hit p hp j hj k _ hx hy]
  rw [dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ray, ray, disp_time]
  simp only [tune, Prod.snd_mul]
  rw [mul_mul_mul_comm, ← exp_add]
  congr 2
  ring

lemma dir_dot (w : L.toMill.Works) (d : ℕ) {p : Nat.Primes} {j : ℕ} (hp : M.good p)
    (hj : 0 < j) {b c : Band} (gb : b.Good) (gc : c.Good)
    {i : L.pane .low b} {k : L.pane .high c}
    (ha : 0 < Shot.area ⟨p,j,.low⟩ ((L.pix .low b).shape i) ((L.pix .high c).shape k)) :
    |L.dir .high c d k ⬝ᵥ L.dir .low b d i - M.value d p j| ≤
      exp (M.load d b + M.load d c - P) := by
  obtain ⟨x,y,hx,hy,e⟩ := w.law.witness _ _ _ ha
  have sx := h.mem_support gb hx
  have sy := h.mem_support gc hy
  rw [← h.ray_exact d hp hj sx.2 sy.2 e, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  let t := M.offset d + tune .low d * b.t
  let u := M.offset d + tune .high d * c.t
  calc
    _ ≤ ∑ _l : Fin M.r, (exp u * exp (t-P) + exp (u-P) * exp t) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ => abs_gap.trans ?_)
      exact add_le_add
        (mul_le_mul (h.dir_level _ _ gc k _) (h.dir_err d gb hx _) (abs_nonneg _) (exp_pos _).le)
        (mul_le_mul (h.dir_err d gc hy _) (h.ray_level _ _ gb sx _) (abs_nonneg _) (exp_pos _).le)
    _ = (2 * M.r) * exp (t + u - P) := by
      rw [← exp_add, ← exp_add,
        show u + (t-P) = t + u - P by ring,
        show u-P+t = t + u - P by ring,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ exp (2 * M.r) * exp (t + u - P) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2 * M.r)]) (exp_pos _).le
    _ ≤ _ := by
      have bt : t + 2 * M.r ≤ M.load d b := by
        dsimp [t, Mission.load, Mission.constant]
        rw [add_right_comm]
        refine add_le_add le_rfl ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_tune]
      have cu : u ≤ M.load d c := offset_le_load _ _ _
      rw [← exp_add, exp_le_exp]
      linarith

end Valid
end Stage
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
