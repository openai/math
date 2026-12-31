module

public import OAI.NumberTheory.Langlands.LabScale.Make
public import OAI.NumberTheory.Langlands.ScaleReplica
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Splice
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Archive
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Endgames

/-!
# Film scale of an archive

Regular scalar alphabet and its finite powers. Cost of one full
scalar = 1. Tiny additive defects for the excision/word projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Run

open SetTheory.Langlands

open _root_.Filter Splicing
open scoped Topology

variable (t : Run) (p : ℕ) [Fact p.Prime]

@[implicit_reducible] def film : LabScale ℕ where
  U := t.u
  R n := (t.s n).b * Real.log p
  pos n := inv_pos.mp ((t.s n).rate_pos p)

instance : (t.film p).U.CI := inferInstanceAs t.u.CI

lemma film_R (n) : (t.film p).R n = (t.s n).b * Real.log p := rfl

lemma log_pos : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma film_top : Tendsto (t.film p).R t.u.f atTop :=
  (tendsto_natCast_atTop_atTop.comp t.b_top).atTop_mul_const (log_pos p)

abbrev UnitCell (n) := ReelDigit p (t.s n).b

abbrev Grid (I : Type) (n) := I → t.UnitCell p n

lemma card_digit (k) : Nat.card (ReelDigit p k) = p ^ k :=
  (Nat.card_congr reelMod.toEquiv).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])

lemma log_unit (n) : logCard (t.UnitCell p n) = (t.film p).R n := by
  rw [logCard, card_digit, Nat.cast_pow, Real.log_pow, film_R]

lemma log_grid (I : Type) [Finite I] (n) :
    logCard (t.Grid p I n) = Nat.card I * (t.film p).R n := by
  rw [logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow, ← t.log_unit]
  rfl

lemma ratio_unit (n) : logCard (t.UnitCell p n) / (t.film p).R n = 1 := by
  rw [log_unit, div_self ((t.film p).pos n).ne']

lemma ratio_grid (I : Type) [Finite I] (n) :
    logCard (t.Grid p I n) / (t.film p).R n = Nat.card I := by
  rw [log_grid, mul_div_cancel_right₀ _ ((t.film p).pos n).ne']

@[implicit_reducible] def unitLab : Replica (t.film p).family :=
  (t.film p).make (t.UnitCell p) ⟨_, .of_forall fun n => (t.ratio_unit p n).le⟩

@[implicit_reducible] def gridLab (I : Type) [Finite I] : Replica (t.film p).family :=
  (t.film p).make (t.Grid p I) ⟨_, .of_forall fun n => (t.ratio_grid p I n).le⟩

variable {t}

lemma ratio_bits (d : t.Bits) (n) :
    Real.log ↑(p ^ d.count n : ℕ) / (t.film p).R n = (d.count n : ℝ) / (t.s n).b := by
  rw [film_R, Nat.cast_pow, Real.log_pow, mul_div_mul_right _ _ (log_pos p).ne']

lemma Bits.fee (d : t.Bits) (A : ℕ → Type)
    (h : ∀ n, Nat.card (A n) = p ^ d.count n) :
    Tendsto (fun n => logCard (A n) / (t.film p).R n) t.u.f (𝓝 d.val) :=
  d.tendsto_val.congr fun n => by rw [logCard, h, ratio_bits]

section
variable (t) {A B : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
variable {f : ∀ n, A n → B n}

lemma tiny_of_few {k : ℕ → ℕ} (h : ∀ n, FewAdd (k n) (f n))
    (hk : Tendsto (fun n => Real.log (k n) / (t.film p).R n) t.u.f (𝓝 0)) :
    (t.film p).TinyDefect f := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk
    (fun n => div_nonneg (logCard_nonneg _) ((t.film p).pos n).le) (fun n => ?_)
  apply div_le_div_of_nonneg_right _ ((t.film p).pos n).le
  rw [← Nat.card_fin (k n)]
  change _ ≤ logCard _
  apply logCard_le_of_card_le
  simpa using Few.ncard_le (h n)

lemma tiny_fixed {k : ℕ} (h : ∀ n, FewAdd k (f n)) :
    (t.film p).TinyDefect f :=
  tiny_of_few t p h (tendsto_const_nhds.div_atTop (t.film_top p))

lemma tiny_toll {k : ℕ → ℕ} {ε : ℕ → ℝ} (h : ∀ n, FewAdd (k n) (f n))
    (hk : ∀ n, Real.log (k n) ≤ ε n * (t.s n).b)
    (he : Tendsto ε t.u.f (𝓝 0)) :
    (t.film p).TinyDefect f := by
  apply tiny_of_few t p h
  have lim : Tendsto (fun n => ε n / Real.log p) t.u.f (𝓝 0) := by
    simpa using he.div_const (Real.log p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => div_nonneg ?_ ((t.film p).pos n).le) (fun n => ?_)
  · simpa [logCard] using logCard_nonneg (Fin (k n))
  · refine (div_le_div_of_nonneg_right (hk n) ((t.film p).pos n).le).trans ?_
    rw [film_R, mul_comm (ε n), mul_div_mul_left]
    exact_mod_cast (t.s n).b_pos.ne'

end

def Bits.pawl (d : t.Bits) (n) : t.UnitCell p n → t.UnitCell p n :=
  pick (d.le n)

def Bits.head (d : t.Bits) (n) : Zipper (t.UnitCell p n) :=
  knot (d.le n)

def Bits.rear (d : t.Bits) (n) : Zipper (t.UnitCell p n) :=
  bobbin (d.count n)

lemma Bits.pawl_tiny (d : t.Bits) : (t.film p).TinyDefect (d.pawl p) :=
  t.tiny_fixed p fun _ => pick_few _

variable {p} {B : Blocks p} {ε : ℕ → ℝ} (skins : ∀ n, B.Skins (t.s n) (ε n))

lemma tiny_coil (he : Tendsto ε t.u.f (𝓝 0)) :
    (t.film p).TinyDefect (fun n => (skins n).y.coil.f) :=
  t.tiny_toll p (fun n => (skins n).y.coil_few) (fun n => (skins n).y_toll) he

lemma tiny_peep (he : Tendsto ε t.u.f (𝓝 0))
    {j} (r : ℕ → B.Helper j) (u : B.Y) :
    (t.film p).TinyDefect (fun n => ((r n).peep (skins n) u).f) :=
  t.tiny_toll p (fun n => (r n).peep_few _ _) (fun n => (skins n).x_toll) he

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Run
