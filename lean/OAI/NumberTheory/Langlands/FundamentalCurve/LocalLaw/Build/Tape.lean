module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Window

/-!
# A causal triple and its price surface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D}

inductive Side | l | m | r

def Side.pick {X : Type} (a b c : X) : Side → X
  | .l => a
  | .m => b
  | .r => c

def Side.aff (t a b : ℝ) := pick a ((1-t)*a+t*b) b

structure Tape (E : Experiments D) (B : Book D) where
  rep : B.Represents E
  t : Fraction
  price : Side → B.Prices
  protocol : B.Protocol t (price .l) (price .m) (price .r)

namespace Tape

variable (T : Tape E B)

/-- Full signal. -/
def reading (s : Side) := B.signal (T.price s)

/-- Generic causal induction on price expressions. -/
theorem derive (P : (Side → B.space → ℝ) → Prop) (i : Fin B.n)
    (aff : ∀ a b, P (fun s _ => Side.aff T.t a b s))
    (add : ∀ f g, P f → P g → P (f + g))
    (mul : ∀ (c : ℝ) f, P f → P (c • f))
    (step : ∀ k, B.stage k < i →
      (∀ j ≤ B.stage k, P (fun s => T.price s j)) →
      P (fun s => T.reading s k)) :
    P (fun s => T.price s i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have old j (hj : j < i) : P (fun s => T.price s j) :=
      ih j hj (fun k hk => step k (hk.trans hj))
    have cong (g : Side → B.space → ℝ) (f h k)
        (h₁ : g .l = f) (h₂ : g .m = h) (h₃ : g .r = k) :
        P g ↔ P (Side.pick f h k) := by
      subst_vars
      rw [show Side.pick (g .l) (g .m) (g .r) = g by funext s; cases s <;> rfl]
    suffices ∀ f h k, ObsCone T.t.val
        (B.Obs (T.price .l) (T.price .m) (T.price .r) i) f h k →
          P (Side.pick f h k) from
      (cong _ _ _ _ rfl rfl rfl).mpr (this _ _ _ (T.protocol.causal i))
    intro f h k h
    induction h with
    | basic x =>
      cases x with
      | price c j hj => exact (cong _ _ _ _ rfl rfl rfl).mp (mul c _ (old j hj))
      | read c k hk =>
        exact (cong _ _ _ _ rfl rfl rfl).mp
          (mul c _ (step k hk (fun j hj => old j (lt_of_le_of_lt hj hk))))
    | aff a b => exact (cong _ _ _ _ rfl rfl rfl).mp (aff a b)
    | add _ _ x y => exact (cong _ _ _ _ rfl rfl rfl).mp (add _ _ x y)
    | @smul c _ _ _ _ _ h => exact (cong _ _ _ _ rfl rfl rfl).mp (mul c _ h)


def paint (s : Side) (n : ℕ) (z : Fin B.n → ℝ) (x : B.space) (j : Fin B.n) :=
  if j.val < n then T.price s j x else z j

def echo (s : Side) (n : ℕ) (z : Fin B.n → ℝ) (k : B.K) (x : B.space) :=
  B.read k (T.paint s n z x) x

theorem range (s i x) : T.price s i x ∈ Icc (B.lo i) (B.hi i) := by
  cases s
  · exact Ioo_subset_Icc_self (T.protocol.left i x)
  · exact Ioo_subset_Icc_self (T.protocol.mid i x)
  · exact Ioo_subset_Icc_self (T.protocol.right i x)

theorem full (s x) : (T.price s · x) ∈ B.zone :=
  ⟨fun _ => (T.range _ _ _).1,fun _ => (T.range _ _ _).2⟩

include T in
theorem lo : B.lo ∈ B.zone :=
  let ⟨x⟩ := B.mean.nonempty
  ⟨le_rfl,(T.full .l x).1.trans (T.full .l x).2⟩

variable {z : Fin B.n → ℝ}

theorem zone (s n x) (hz : z ∈ B.zone) : T.paint s n z x ∈ B.zone :=
  ⟨fun j => by unfold paint; split; exact (T.range _ _ _).1; exact hz.1 j,
    fun j => by unfold paint; split; exact (T.range _ _ _).2; exact hz.2 j⟩

theorem early {k : B.K} {n : ℕ} (s) (hk : (B.stage k).val < n) (hz : z ∈ B.zone) :
    T.echo s n z k = T.reading s k := by

  ext x
  exact congrFun (T.rep.past k _ _ (T.zone s n x hz) (T.full s x)
    (fun j hj => ite_eq_left (lt_of_le_of_lt (Fin.le_def.mp hj) hk))) x

theorem echo_continuous {Y : Type} [TopologicalSpace Y] (s n)
    {x : Y → B.space} {q : Y → Fin B.n → ℝ} (cx : Continuous x)
    (cq : Continuous q) (hq : ∀ y, q y ∈ B.zone)
    (hp : ∀ i : Fin B.n, i.val < n → Continuous (T.price s i)) :
    Continuous (fun y => T.paint s n (q y) (x y)) ∧
    ∀ k, Continuous fun y => T.echo s n (q y) k (x y) := by
  have cp : Continuous (fun y => T.paint s n (q y) (x y)) := by
    refine continuous_pi fun j => ?_
    by_cases h : j.val < n
    · simpa [paint,h,Function.comp_def] using (hp j h).comp cx
    · simpa [paint,h,Function.comp_def] using (continuous_apply j).comp cq
  refine ⟨cp, fun k => ?_⟩
  exact (T.rep.continuous k).comp_continuous (cp.prodMk cx)
    (fun y => ⟨T.zone s n _ (hq y),trivial⟩)

theorem cp (s i) : Continuous (T.price s i) := by
  refine T.derive (fun f => Continuous (f s)) i (fun _ _ => continuous_const)
    (fun _ _ hf hg => hf.add hg) (fun c _ h => h.const_mul c) ?_
  intro k _ h
  change Continuous (T.reading s k)
  rw [← T.early s (Nat.lt_succ_self _) T.lo]
  exact (T.echo_continuous _ _ continuous_id continuous_const (fun _ => T.lo)
    (fun j hj => h j (Nat.le_of_lt_succ hj))).2 k

theorem ce (s n k) (hz : z ∈ B.zone) : Continuous (T.echo s n z k) :=
  (T.echo_continuous s n continuous_id continuous_const (fun _ => hz)
    fun _ _ => T.cp _ _).2 k

omit [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] in
theorem update (i : Fin B.n) (hz : z ∈ B.zone) {t : ℝ} (ht : t ∈ Icc (B.lo i) (B.hi i)) :
    Function.update z i t ∈ B.zone := by
  constructor
  · intro j
    by_cases h : j = i
    · simpa [h] using ht.1
    · rw [Function.update_of_ne h]
      exact hz.1 j
  · intro j
    by_cases h : j = i
    · simpa [h] using ht.2
    · rw [Function.update_of_ne h]
      exact hz.2 j

theorem flip (s) (i : Fin B.n) (z x) :
    T.paint s i.val (Function.update z i (T.price s i x)) x =
      T.paint s (i.val + 1) z x := by
  ext j
  rcases lt_trichotomy j.val i.val with h|h|h
  · rw [paint,ite_eq_left h,paint,ite_eq_left (Nat.lt_succ_of_lt h)]
  · obtain rfl := Fin.ext h
    simp [paint]
  · rw [paint,ite_eq_right h.not_gt,paint,ite_eq_right (not_lt.mpr h),Function.update_of_ne]
    exact ne_of_gt h -- Fin

theorem change (s) (i : Fin B.n) (z k x) :
    T.echo s i.val (Function.update z i (T.price s i x)) k x =
      T.echo s (i.val + 1) z k x := by rw [echo,echo,flip]


theorem sweep (s) (i : Fin B.n) (hz : z ∈ B.zone) :
    Continuous (fun y : Icc (B.lo i) (B.hi i) × B.space =>
      T.paint s i.val (Function.update z i y.1.val) y.2) ∧
    ∀ k, Continuous (fun y : Icc (B.lo i) (B.hi i) × B.space =>
      T.echo s i.val (Function.update z i y.1.val) k y.2) := by
  have cq : Continuous (fun y : Icc (B.lo i) (B.hi i) × B.space =>
      Function.update z i y.1.val) :=
    continuous_const.update i (continuous_subtype_val.comp continuous_fst)
  exact T.echo_continuous s i.val continuous_snd cq
    (fun y => update i hz y.1.property) (fun _ _ => T.cp _ _)

end Tape
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
