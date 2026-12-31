module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Station
public import OAI.NumberTheory.Langlands.AG.EStamp
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span

/-!
# Touch evaluations of a capped ideal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall Crewed Filter
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {Y : Model O T} {d : ℕ} {u : ℝ}
variable {M : Farm O}

def crust (s : EStamp M.gd) (n : ℕ) : QIdeal M.space :=
  s.stamp.ideal ⊔ QIdeal.spanOne M.param.sec ^ n

variable (s : EStamp M.gd) (n : ℕ)

lemma val_crust {A} (x : M.space A) :
    (crust s n).val x = s.stamp.ideal.val x ⊔ Ideal.span {M.param.val x ^ n} := by
  rw [crust, QIdeal.val_sup, QIdeal.val_pow, QIdeal.val_spanOne, Ideal.span_singleton_pow]
  rfl

lemma mem_crust {A} (x : M.space A) : M.param.val x ^ n ∈ (crust s n).val x := by
  rw [val_crust]
  exact (show Ideal.span _ ≤ _ from le_sup_right) (Ideal.subset_span (Set.mem_singleton _))

lemma fg_crust : (crust s n).FG :=
  s.stamp.fg.sup ((QIdeal.fg_spanOne _).pow _)

lemma keeps_crust : M.gd.KeepsIdeal (crust s n) := by
  refine QIdeal.ext fun a => ?_
  have e := congrArg (fun I : QIdeal M.gd.arr => I.val a) s.invariant
  rw [QIdeal.val_pull, QIdeal.val_pull] at e ⊢
  rw [val_crust, val_crust, e, M.param.inv (a := a) ⟨rfl, rfl⟩]

lemma sub_crust : (crust s n).vanishing ⊆ M.param.sec.zeroSet := by
  intro x
  cases x
  rename_i A x p
  rw [QIdeal.mem_vanishing, Parameter.point_zeroSet]
  exact fun h => p.isPrime.mem_of_pow_mem n (h (mem_crust s n x))

def bite (z : M.param.Touch) : ℝ :=
  z.A.vIdeal ((crust s n).val z.x)

variable (z : M.param.Touch)

lemma value_pow {k : Type} [CommRing k] (A : ValEnv k) {r : A.R} (hr : r ≠ 0) :
    A.val (A.ι (r ^ n)) = n * A.val (A.ι r) := by
  rw [map_pow]
  have nr : A.ι r ≠ 0 := by rwa [Ne, A.ι_eq_zero]
  induction n with
  | zero => rw [pow_zero, A.val_one, Nat.cast_zero, zero_mul]
  | succ n ih => rw [pow_succ, A.val_mul (pow_ne_zero _ nr) nr, ih, Nat.cast_succ, add_mul, one_mul]

lemma bite_le : bite s n z ≤ n := by
  have h := z.A.vIdeal_le (mem_crust s n z.x) (pow_ne_zero n z.hx)
  rwa [value_pow n _ z.hx, z.norm, mul_one] at h

lemma stale (h : bite s n z < n) :
    (crust s n).val z.x = s.stamp.ideal.val z.x := by
  rw [val_crust]
  rcases total_of (· ≤ ·) (s.stamp.ideal.val z.x) (Ideal.span {M.param.val z.x ^ n}) with g|g
  · rw [bite, val_crust, sup_eq_right.mpr g, z.A.vIdeal_span (pow_ne_zero n z.hx),
      value_pow n _ z.hx, z.norm, mul_one] at h
    exact (lt_irrefl _ h).elim
  · exact sup_eq_left.mpr g

lemma bite_eq {r : z.A.R} (hr : r ≠ 0) (e : s.stamp.ideal.val z.x = Ideal.span {r}) :
    bite s n z = min (z.A.val (z.A.ι r)) n := by
  rcases (bite_le s n z).eq_or_lt with h|h
  · have g : r ∈ (crust s n).val z.x := by
      rw [val_crust, e]
      exact (show Ideal.span _ ≤ _ from le_sup_left) (Ideal.subset_span (Set.mem_singleton _))
    rw [h, min_eq_right (h.ge.trans (z.A.vIdeal_le g hr))]
  · have val : bite s n z = z.A.val (z.A.ι r) := by
      rw [bite, stale s n z h, e, z.A.vIdeal_span hr]
    rw [← val, min_eq_left h.le]

lemma bite_bot (e : s.stamp.ideal.val z.x = ⊥) : bite s n z = n := by
  rw [bite, val_crust, e, bot_sup_eq, z.A.vIdeal_span (pow_ne_zero n z.hx),
    value_pow n _ z.hx, z.norm, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
