module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vox

/-!
# Kernels in a divisible reservoir

Consider a tower of readings exact for multiplication by powers
of p. For scalar x dividing such a power (modulo common annihilator)
take its kernel or "fibre" in the tower.

We show how to compute it by complement *on the nose*, including
all rank/overlap laws of a real kernel. The argument is elementary
and works directly on literal rings, without a virtual module
structure on finite groups or an ambient abelian category.

Write xa = p^n modulo annihilator. Claim fibre is a W_n.
Indeed loss under x for any P ≤ W_m is at most its length:
with V = W_(n+m), bound loss on a V (contains W_m) by writing

  ℓ(a V) − ℓ(xa V) = ℓ(a V) − ℓ(W_m)
                    ≤ ℓ(p^m a V) = ℓ(a W_n),

since loss under p^m never exceeds ℓ(W_m). This proves the claim
and exactness by applying to the join of P with a W_n.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vox

open EN AddGroup

variable {G : Geo finiteKit} {R A : Type} [CommRing R] [AddCommGroup A] [FG A]

/-- Tower exact in powers of p. -/
structure Reservoir (j : A →+ R) (p : R) (W : ℕ → Vox G R) : Prop where
  stable (n) : (W n).Stable
  seen (n) : (W n).Seen j
  shift (n m) : p^n • W (n+m) = W m
  size_add (n m) : (W (n+m)).size j = (W n).size j + (W m).size j

/-- Inside the tower. -/
def Wet (W : ℕ → Vox G R) (P : Vox G R) : Prop := ∃ n, P ≤ W n

/-- Greatest Wet reading killed by x. -/
def fibre (W : ℕ → Vox G R) (x : R) : Vox G R :=
  Classical.epsilon (IsGreatest {P | Wet W P ∧ x • P = ⊥})

/-- Complementary scalar at level n. -/
def Back (p : R) (W : ℕ → Vox G R) (x : R) (n : ℕ) (a : R) : Prop :=
  ∀ m, (x*a - p^n) • W m = ⊥

/-- Has a complement. -/
def Clef (p : R) (W : ℕ → Vox G R) (x : R) : Prop := ∃ n a, Back p W x n a

variable {W V : ℕ → Vox G R} {j : A →+ R} {p x y a : R} {n m : ℕ}
variable {P Q : Vox G R}

lemma Back.clef (h : Back p W x n a) : Clef p W x := ⟨_, _, h⟩

lemma Back.left (h : Back p W (x*y) n a) : Back p W x n (y*a) :=
  fun m => by rw [← mul_assoc]; exact h _

lemma Back.right (h : Back p W (x*y) n a) : Back p W y n (x*a) :=
  (mul_comm x y ▸ h : Back p W (y*x) n a).left

lemma Clef.left : Clef p W (x*y) → Clef p W x := fun ⟨_,_,h⟩ => h.left.clef
lemma Clef.right : Clef p W (x*y) → Clef p W y := fun ⟨_,_,h⟩ => h.right.clef

lemma Wet.down (h : Wet W P) (le : Q ≤ P) : Wet W Q :=
  let ⟨_,k⟩ := h; ⟨_, le.trans k⟩

lemma Wet.up (h : Wet W P) (le : W ≤ V) : Wet V P :=
  let ⟨_,k⟩ := h; ⟨_, k.trans (le _)⟩

namespace Reservoir

variable (r : Reservoir j p W)
include r

lemma mono : Monotone W := by
  intro n m le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm]
  exact (r.shift k n).symm.trans_le (r.stable ..)

lemma sup (h : Wet W P) (k : Wet W Q) : Wet W (P ⊔ Q) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,k⟩ := k
  exact ⟨max n m, sup_le (h.trans (r.mono (le_max_left ..))) (k.trans (r.mono (le_max_right ..)))⟩

lemma act (h : Wet W P) (x : R) : Wet W (x • P) :=
  let ⟨_,le⟩ := h; ⟨_, (act_mono x le).trans (r.stable ..)⟩

end Reservoir

variable [Echo.Caliper G]

lemma back_pow_p (p : R) (W : ℕ → Vox G R) (n : ℕ) :
    Back p W (p^n) n 1 :=
  fun _ => by rw [mul_one, sub_self, act_zero]

lemma Wet.mem_ann (h : Wet W P) (k : ∀ n, x ∈ (W n).ann) : x ∈ P.ann :=
  let ⟨_,le⟩ := h; ann_anti le (k _)

lemma Back.down (h : Back p W x n a) (le : V ≤ W) : Back p V x n a :=
  fun m => ann_anti (le m) (h m)

lemma Clef.down (h : Clef p W x) (le : V ≤ W) : Clef p V x :=
  let ⟨_,_,k⟩ := h; (k.down le).clef

lemma Back.mul (h : Back p W x n a) {b : R} (k : Back p W y m b) :
    Back p W (x*y) (n+m) (a*b) := by
  intro l
  rw [pow_add, show x*y*(a*b) - p^n*p^m =
    y*b*(x*a - p^n) + p^n*(y*b - p^m) by ring]
  exact (W l).ann.add_mem
    ((W l).ann.mul_mem_left _ (h l)) ((W l).ann.mul_mem_left _ (k l))

lemma Clef.mul (h : Clef p W x) (k : Clef p W y) : Clef p W (x*y) :=
  let ⟨_,_,b⟩ := h; let ⟨_,_,c⟩ := k; (b.mul c).clef

lemma size_bot (j : A →+ R) : (⊥ : Vox G R).size j = 0 := Echo.len_bot

namespace Reservoir

variable (r : Reservoir j p W)
include r

lemma wets (h : Wet W P) : P.Seen j :=
  let ⟨_,le⟩ := h; (r.seen _).down le

lemma zero : W 0 = ⊥ := by
  have e := r.size_add 0 0
  rw [Nat.add_zero] at e
  exact ((r.seen 0).eq bot_le (by rw [size_bot]; linarith)).symm

lemma loss_bound (b : Back p W x n a) (h : Wet W P) :
    P.size j - (x • P).size j ≤ (a • W n).size j := by
  obtain ⟨m,le⟩ := h
  have e : x • a • W (n+m) = W m := by
    rw [← mul_smul, act_eq (b _), r.shift]
  have sall := r.seen (n+m)
  have sub := r.stable (n+m) a
  have i : P ≤ a • W (n+m) :=
    le.trans (e.symm.trans_le ((r.stable _).act a x))
  refine ((sall.down sub).loss_act i x).trans ?_
  have k := sall.loss_act sub (p^m)
  rw [act_comm, add_comm n m, r.shift, r.size_add] at k
  rw [e, add_comm n m]
  linarith

lemma greatest (b : Back p W x n a) :
    IsGreatest {P | Wet W P ∧ x • P = ⊥} (a • W n) := by
  have w : Wet W (a • W n) := ⟨n, r.stable ..⟩
  have k : x • a • W n = ⊥ := by
    rw [← mul_smul, act_eq (b _)]
    exact (r.shift n 0).trans r.zero
  refine ⟨⟨w,k⟩, ?_⟩
  rintro P ⟨w',k'⟩
  have ws := r.sup w' w
  have l := r.loss_bound b ws
  rw [act_sup, k', k, sup_bot_eq, size_bot, sub_zero] at l
  exact sup_eq_right.mp ((r.wets ws).eq le_sup_right l).symm

lemma complement (b : Back p W x n a) : fibre W x = a • W n :=
  (Classical.epsilon_spec (p := IsGreatest _) ⟨_,r.greatest b⟩).unique (r.greatest b)

lemma pow_p (n : ℕ) : fibre W (p^n) = W n := by
  rw [r.complement (back_pow_p _ _ _), one_smul]

lemma one : fibre W 1 = ⊥ := by simpa only [pow_zero, r.zero] using r.pow_p 0

section

variable (cx : Clef p W x)
include cx

lemma fibre_greatest : IsGreatest {P | Wet W P ∧ x • P = ⊥} (fibre W x) := by
  obtain ⟨_,_,b⟩ := cx; rw [r.complement b]; exact r.greatest b

lemma wet : Wet W (fibre W x) := (r.fibre_greatest cx).1.1

lemma killed : x ∈ (fibre W x).ann := (r.fibre_greatest cx).1.2

lemma upper (h : Wet W P) (k : x ∈ P.ann) : P ≤ fibre W x :=
  (r.fibre_greatest cx).2 ⟨h,k⟩

lemma stable_fibre : (fibre W x).Stable := by
  obtain ⟨_,_,b⟩ := cx; rw [r.complement b]; exact (r.stable _).act _

/-- The kernel length identity. -/
lemma loss_eq (h : Wet W P) (le : fibre W x ≤ P) :
    P.size j - (x • P).size j = (fibre W x).size j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨_,_,b⟩ := cx; rw [r.complement b]; exact r.loss_bound b h
  · have m := (r.wets h).loss_act le x
    rwa [mem_ann.mp (r.killed cx), size_bot, sub_zero] at m

lemma size_sup (h : Wet W P) :
    (P ⊔ fibre W x).size j = (x • P).size j + (fibre W x).size j := by
  have m := r.loss_eq cx (r.sup h (r.wet cx)) le_sup_right
  rwa [act_sup, mem_ann.mp (r.killed cx), sup_bot_eq, sub_eq_iff_eq_add'] at m

lemma overlap (h : Wet W P) :
    ((fibre W x).run j ⊓ P.run j).len = P.size j - (x • P).size j := by
  have m := r.size_sup cx h
  unfold size at *
  rw [run_sup, sup_comm] at m
  linarith [Echo.valuation ((fibre W x).run j) (P.run j)]

lemma mono_fibre (s : Reservoir j p V) (le : V ≤ W) :
    fibre V x ≤ fibre W x :=
  r.upper cx ((s.wet (cx.down le)).up le) (s.killed (cx.down le))

end

lemma act_fibre (c : Clef p W (x*y)) :
    x • fibre W (x*y) = fibre W y := by
  obtain ⟨_,_,b⟩ := c
  rw [r.complement b, r.complement b.right, mul_smul]

lemma le_fibre_mul (c : Clef p W (x*y)) : fibre W x ≤ fibre W (x*y) :=
  r.upper c (r.wet c.left) (Ideal.mul_mem_right _ _ (r.killed c.left))

lemma fibre_mul (c : Clef p W (x*y)) :
    (fibre W (x*y)).size j = (fibre W x).size j + (fibre W y).size j := by
  have m := r.loss_eq c.left (r.wet c) (r.le_fibre_mul c)
  rwa [r.act_fibre c, sub_eq_iff_eq_add] at m

lemma clip (s : Reservoir j p V) (le : V ≤ W) (b : Back p W x n a) :
    (fibre V x).run j = (fibre W x).run j ⊓ (V n).run j := by
  have b' := b.down le
  have i : fibre V x ≤ V n := by rw [s.complement b']; exact s.stable ..
  apply Echo.eq_of_le_len (le_inf (r.mono_fibre b.clef s le j) (i j))
  rw [r.overlap b.clef ⟨_, le n⟩, s.loss_eq b'.clef ⟨_,le_rfl⟩ i]

lemma trim (s : Reservoir j p V) (le : V ≤ W) (cx : Clef p W x)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ n, (V n).run j = ((W n).run j).trim t) :
    (fibre V x).run j = ((fibre W x).run j).trim t := by
  obtain ⟨n,_,b⟩ := cx
  have i : fibre W x ≤ W n := by rw [r.complement b]; exact r.stable ..
  rw [r.clip s le b, h]
  exact le_antisymm
    (Echo.le_trim inf_le_left ((Echo.trim_bound _ ht).mono inf_le_right))
    (le_inf (Echo.trim_le _ ht) (Echo.trim_mono ht (i j)))

lemma drop_fibre (s : Reservoir j p V) (le : V ≤ W) (cx : Clef p W x)
    {t : ℝ} (h : ∀ n, (W n).drop t = V n) :
    (fibre W x).drop t = fibre V x := by
  obtain ⟨_,_,b⟩ := cx
  rw [r.complement b, s.complement (b.down le), ← act_drop, h]

lemma acts_fibre (s : Reservoir j p V) (cx : Clef p W x)
    (h : ∀ n, y • W n = V n) :
    y • fibre W x = fibre V x := by
  obtain ⟨_,_,b⟩ := cx
  have le : V ≤ W := fun n => (h n).symm.trans_le (r.stable ..)
  rw [r.complement b, s.complement (b.down le), act_comm, h]

lemma sup_fibre {U} (s : Reservoir j p V) (a : Reservoir j p U)
    (h : ∀ n, W n = V n ⊔ U n) (cx : Clef p W x) :
    fibre W x = fibre V x ⊔ fibre U x := by
  have v : V ≤ W := fun n => (h n).ge.trans' le_sup_left
  have u : U ≤ W := fun n => by rw [h]; exact le_sup_right
  obtain ⟨_,_,b⟩ := cx
  rw [r.complement b, s.complement (b.down v), a.complement (b.down u), h, act_sup]

end Reservoir

/-! ## Defect through flags -/

/-- Overlap length on j. -/
def collision (j : A →+ R) (P Q : Vox G R) : ℝ :=
  (P.run j ⊓ Q.run j).len

lemma collision_comm (j : A →+ R) (P Q : Vox G R) : collision j P Q = collision j Q P := by
  unfold collision; rw [inf_comm]

lemma loss_subadd (x y : R) (s : P.Seen j) (a : P.Stable) :
    P.size j - ((x*y) • P).size j ≤
    (P.size j - (x • P).size j) + (P.size j - (y • P).size j) := by
  rw [mul_smul]
  linarith [s.loss_act (a y) x]

namespace Reservoir

variable (r : Reservoir j p W)
include r

lemma collision_mul (c : Clef p W (x*y)) (w : Wet W P) (a : P.Stable) :
    collision j (fibre W (x*y)) P ≤
    collision j (fibre W x) P + collision j (fibre W y) P := by
  unfold collision
  rw [r.overlap c w, r.overlap c.left w, r.overlap c.right w]
  exact loss_subadd x y (r.wets w) a

lemma collision_factor {z : R} (cx : Clef p W (z*x)) (cy : Clef p W (z*y)) :
    collision j (fibre W (z*x)) (fibre W (z*y)) =
      (fibre W z).size j + collision j (fibre W x) (fibre W y) := by
  unfold collision
  rw [r.overlap cx (r.wet cy), r.overlap cx.right (r.wet cy.right),
    mul_smul, act_comm, r.act_fibre cy, r.fibre_mul cy, add_sub_assoc]

end Reservoir
end OAI.NumberTheory.Langlands.WeightMonodromy.Vox
