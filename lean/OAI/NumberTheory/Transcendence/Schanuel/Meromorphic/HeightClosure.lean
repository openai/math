module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Height
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# Clearing height budgets by closure properties

Functions of a place and of parameters (samples) are managed
if bounded with expense of mean O(1+height(center)) uniformly;
place-expense can depend only on the center (zone) and the place.
Managed quantities form an integrally closed-in-ambient-ring
subalgebra in the sense of the `roots` lemma below. At full samples
(center and place, no restrictions), complex-valued functions of the
center alone can furthermore be inverted, by product formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
open Places Real Polynomial

structure Fund (b : ℂ → Place → ℝ) : Prop where
  nonneg (t v) : 0 ≤ b t v
  light (t) : Light (b t)
  bound : ∃ C, 0 ≤ C ∧ ∀ (t) (μ : Law), μ.mean (b t) ≤ C * (1 + μ.h t)

variable {b c : ℂ → Place → ℝ}

lemma Fund.a : Fund (fun _ v => v.a) where
  nonneg _ := Place.a_nonneg
  light _ := .a
  bound := ⟨1, zero_le_one, fun t μ => by simpa using μ.h_nonneg t⟩

lemma Fund.add (hb : Fund b) (hc : Fund c) : Fund (fun t v => b t v + c t v) where
  nonneg t v := add_nonneg (hb.nonneg t v) (hc.nonneg t v)
  light t := (hb.light t).add (hc.light t)
  bound := by
    obtain ⟨B,hB,h⟩ := hb.bound; obtain ⟨C,hC,k⟩ := hc.bound
    refine ⟨B+C, add_nonneg hB hC, fun t μ => ?_⟩
    rw [mean_add, add_mul]
    exact add_le_add (h ..) (k ..)

variable {S T : Type*}

def BoundBy (s : S → ℂ × Place) (b : ℂ → Place → ℝ) (x : S → ℂ) : Prop :=
  ∀ i, (s i).2.abv (x i) ≤ exp (b (s i).1 (s i).2)

def Managed (s : S → ℂ × Place) (x : S → ℂ) : Prop :=
  ∃ b, Fund b ∧ BoundBy s b x

variable {s : S → ℂ × Place} {x y : S → ℂ}

lemma BoundBy.mono (h : BoundBy s b x) (le : ∀ t v, b t v ≤ c t v) : BoundBy s c x :=
  fun i => (h i).trans (exp_le_exp.mpr (le ..))

namespace Managed

lemma comp (h : Managed s x) (g : T → S) : Managed (fun i => s (g i)) (fun i => x (g i)) := by
  obtain ⟨_,hb,b⟩ := h; exact ⟨_,hb,fun i => b _⟩

lemma small (h : ∀ i, (s i).2.abv (x i) ≤ 1) : Managed s x :=
  ⟨_,.a,fun i => (h i).trans (one_le_exp_iff.mpr (Place.a_nonneg _))⟩

lemma zero : Managed s (fun _ => 0) := small (by simp)
lemma one : Managed s (fun _ => 1) := small (by simp)

lemma neg (h : Managed s x) : Managed s (fun i => -x i) := by
  obtain ⟨_,hb,b⟩ := h; exact ⟨_,hb,fun i => by simpa using b i⟩

lemma mul (h : Managed s x) (k : Managed s y) : Managed s (fun i => x i * y i) := by
  obtain ⟨_,hb,b⟩ := h; obtain ⟨_,hc,c⟩ := k
  exact ⟨_,hb.add hc,fun i => Place.mul_le _ (b i) (c i)⟩

lemma add (h : Managed s x) (k : Managed s y) : Managed s (fun i => x i + y i) := by
  obtain ⟨b,hb,h⟩ := h; obtain ⟨c,hc,k⟩ := k
  refine ⟨_, Fund.a.add (hb.add hc), fun i => ?_⟩
  let both t v := b t v + c t v
  have b' : BoundBy s both x := h.mono fun t v => le_add_of_nonneg_right (hc.nonneg t v)
  have c' : BoundBy s both y := k.mono fun t v => le_add_of_nonneg_left (hb.nonneg t v)
  refine (Place.add_le _ (b' i) (c' i)).trans (exp_le_exp.mpr (add_le_add ?_ le_rfl))
  exact mul_le_of_le_one_right (Place.a_nonneg _)
    (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])

def ring (s : S → ℂ × Place) : Subring (S → ℂ) where
  carrier := {x | Managed s x}
  add_mem' := add
  mul_mem' := mul
  neg_mem' := neg
  zero_mem' := zero
  one_mem' := one

lemma pow (h : Managed s x) (n : ℕ) : Managed s (fun i => x i ^ n) :=
  (ring s).pow_mem (x := x) h n

lemma sub (h : Managed s x) (k : Managed s y) : Managed s (fun i => x i - y i) :=
  (ring s).sub_mem (x := x) (y := y) h k

abbrev Full (z : ℂ → ℂ) := Managed id (fun i : ℂ × Place => z i.1)

lemma of_full {z} (h : Full z) : Managed s (fun i => z (s i).1) :=
  h.comp s

lemma full_iff (z) : Full z ↔
    ∃ C, 0 ≤ C ∧ ∀ (t) (μ : Law), μ.h (z t) ≤ C * (1 + μ.h t) := by
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨C,hC,k⟩ := hb.bound
    exact ⟨C,hC,fun t μ =>
      (μ.h_le (hb.light t) (hb.nonneg t) (fun v => h (t,v))).trans (k t μ)⟩
  · exact fun k =>
      ⟨(fun t v => max (v.log (z t)) 0), ⟨fun _ _ => le_max_right ..,
        fun _ => (LogBoundedOn.log _).max .zero,k⟩,
        fun _ => Place.le_exp_max_log ..⟩

lemma center : Managed s (fun i => (s i).1) :=
  of_full ((full_iff id).mpr ⟨1,zero_le_one,by intros; dsimp; linarith⟩)

lemma full_inv {z} (h : Full z) : Full (fun t => (z t)⁻¹) := by
  simpa only [full_iff, Law.h_inv] using h

lemma intCast (n : ℤ) : Managed s (fun _ => (n : ℂ)) := by
  have t : Managed s (n : S → ℂ) := intCast_mem (ring s) n
  exact t

lemma ratCast (q : ℚ) : Managed s (fun _ => (q : ℂ)) := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul (intCast _) (of_full (full_inv (z := fun _ => q.den) (by
    simpa using intCast (s := id) (q.den : ℤ))))

lemma eval (h : Managed s x) (P : ℚ[X]) :
    Managed s (fun i => P.eval₂ (algebraMap ℚ ℂ) (x i)) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => simp only [eval₂_add]; exact p.add q
  | monomial n a =>
    simp only [eval₂_monomial, eq_ratCast]
    exact (ratCast a).mul (h.pow n)

lemma diff_geo (h : Managed s x) (k : Managed s y) (P : ℚ[X]) :
    ∃ z : S → ℂ, Managed s z ∧ ∀ i,
      P.eval₂ (algebraMap ℚ ℂ) (x i) - P.eval₂ (algebraMap ℚ ℂ) (y i) =
        (x i-y i)*z i := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨_,zero,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha,ea⟩ := hp; obtain ⟨b,hb,eb⟩ := hq
    refine ⟨_,ha.add hb,fun i => ?_⟩
    rw [eval₂_add, eval₂_add, mul_add, ← ea, ← eb]
    ring
  | monomial n a hn =>
    obtain ⟨r,hr,e⟩ := hn
    refine ⟨_, (h.mul hr).add (k.eval (C a * X^n)), fun i => ?_⟩
    rw [pow_succ, ← mul_assoc, eval₂_mul_X, eval₂_mul_X]
    linear_combination x i * e i

lemma all {ι : Type*} (f : ι → S → ℂ) (hf : ∀ k, Managed s (f k)) (w : Finset ι) :
    ∃ b, Fund b ∧ ∀ k ∈ w, BoundBy s b (f k) := by
  classical
  induction w using Finset.induction_on with
  | empty => exact ⟨_,.a,by simp⟩
  | @insert a w _ ih =>
    obtain ⟨b,hb,h⟩ := hf a; obtain ⟨c,hc,k⟩ := ih
    refine ⟨_,hb.add hc,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hw
    · exact h.mono (fun t v => le_add_of_nonneg_right (hc.nonneg t v))
    · exact (k _ hw).mono (fun t v => le_add_of_nonneg_left (hb.nonneg t v))

lemma root (v : Place) {P : ℂ[X]} (hp : P.Monic) {z : ℂ} (hz : P.IsRoot z)
    {h : ℝ} (hc : ∀ n, v.abv (P.coeff n) ≤ exp h) :
    v.abv z ≤ exp (v.a + h) := by
  cases v with
  | arch σ =>
    rw [Place.a_arch, exp_add, ← Place.norm_hom]
    refine (Arith.norm_root_le (a := exp h) (hp.map _).ne_zero hz.map ?_).trans ?_
    · intro n
      rw [coeff_map, (hp.map _).leadingCoeff, norm_one, mul_one]
      exact hc n
    · gcongr
      linarith [add_one_le_exp 1]
  | fin v =>
    rw [Place.a_fin, zero_add]
    exact Arith.abv_root_le v.abv v.nonarch hp.ne_zero hz (fun i => by simpa [hp.leadingCoeff] using hc i)

/-- Monic equations over a fixed ring of managed functions. -/
lemma roots {R : Type*} [CommRing R] (f : S → R →+* ℂ)
    (hf : ∀ a, Managed s (fun i => f i a))
    {P : R[X]} (hp : P.Monic)
    (hx : ∀ i, (P.map (f i)).IsRoot (x i)) : Managed s x := by
  obtain ⟨b,hb,h⟩ := all _ (fun n => hf (P.coeff n)) P.support
  refine ⟨_,.add .a hb,fun i => root _ (hp.map _) (hx i) (fun n => ?_)⟩
  rw [coeff_map]
  by_cases e : P.coeff n = 0
  · simp [e,exp_nonneg]
  · exact h n (mem_support_iff.mpr e) i

end Managed
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
