module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Move kernel constraints by crossings inside a period
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G}
variable [LengthComplete R.G]

omit [LengthComplete R.G] in
private lemma two {A B : Type*} [Lattice A] [OrderTop A] [Ranked A]
    [Lattice B] [OrderTop B] (r : Subrank B) (w : ℝ) (pos : 0 < w)
    (s : A → B) (m : Monotone s)
    (rk' : ∀ x, r (s x) = w * rk x)
    {a b : A} {c d : B} (hc : r.gap c (s a) = 0) (hd : r.gap d (s b) = 0)
    (sup : c ⊔ d = ⊤) :
    a ⊔ b = ⊤ ∧ r.gap (c ⊓ d) (s (a ⊓ b)) = 0 := by
  have le := r.gap_sup_inf c (s a) d (s b)
  rw [hc, hd, sup, r.gap_of_ge le_top, zero_add] at le
  obtain ⟨full, sub⟩ := (add_eq_zero_iff_of_nonneg
    (sub_nonneg.mpr (r.mono (show s a ⊔ s b ≤ ⊤ from le_top))) (r.gap_nonneg ..)).mp
      (le.antisymm (add_nonneg (sub_nonneg.mpr (r.mono le_top)) (r.gap_nonneg ..)))
  have ge : r (s (a ⊔ b)) = r (s a ⊔ s b) := by
    refine le_antisymm (?_ : _) (r.mono (sup_le (m le_sup_left) (m le_sup_right)))
    rw [← sub_eq_zero.mp full]
    exact r.mono le_top
  constructor
  · apply eq_of_le_of_rk_ge le_top
    apply le_of_mul_le_mul_left _ pos
    rw [← rk', ← rk', ge, ← sub_eq_zero.mp full]
    exact r.mono le_top

  · apply le_antisymm _ (r.gap_nonneg ..)
    apply (r.gap_triangle _ (s a ⊓ s b) _).trans
    rw [sub, zero_add, r.gap_of_ge (le_inf (m inf_le_left) (m inf_le_right))]
    have v := r.mod (s a) (s b)
    rw [← ge, rk', rk', rk', ← mul_add, ← rk_sup_add_rk_inf, mul_add] at v
    rw [rk', add_left_cancel v, sub_self]

open Profile

/-- `move l e b f f'`: inside specialization, the actual constraint `f`
implies (in evaluation `e`) even the specialized constraint `f'`.
For instance, if `f'` sits in a period (relative to width) and
the constraints are aligned for a crossing. -/
def move (l : t.Label G) (e : P.Eval p) (b : ℝ) (f f' : Profile G) : Prop :=
  e.gap (l.actual p (logPrime p) 0 b f) (l.spKernel p (logPrime p) 0 b f') = 0

omit [T2Space G] [SecondCountableTopology G] in
lemma move_sup [EvalRank] (v : l.ValidAt p h) {e : P.Eval p} {b x : ℝ} (hb : 0 < b)
    {f f' g g'} (mf : move l e b f f') (mg : move l e b g g')
    (disj : f ⊓ g = 0) (per : f ⊔ g ≤ slab x (x + logPrime p) 1) :
    l.kernel (logPrime p) f' ⊔ l.kernel (logPrime p) g' = ⊤ ∧
      move l e b (f ⊔ g) (f' ⊔ g') := by
  have hw := (logPrime_pos p).le
  have ac := v.actual_laws hw 0 b
  unfold move Tape.Label.spKernel
  rw [ac.sup, (v.label.kernel_laws v.tape hw).sup]
  have := v.tape.places
  let good := this.spec v.mem
  have hl := (P.place p).isLocal_reduce 0 b (t.T (logPrime p)).obj
  apply two (e.subrank hl) (width 0 b) (by simp [width, hb])
    (P.sp p 0 b (t.T (logPrime p))) (this.sp_mono v.mem ..) _ mf mg
  · rw [← ac.inf_of_rank (v.actual_rank_slab (by simp) zero_le_one
      (by simp) per 0 b), disj, ac.zero]
  exact e.len_sp (P.spec p) 0 b _

omit [T2Space G] [SecondCountableTopology G] in
lemma ev_push [EvalRank] (v : l.ValidAt p h) {e : P.Eval p} {b x : ℝ} (hb : 0 < b)
    {B : Box L} (small : B.age ≤ 1)
    {f f' g} (mf : move l e b f f') (mg : move l e b g B.profile)
    (disj : f ⊓ g = 0) (per : f ⊔ g ≤ slab x (x + logPrime p) 1) :
    (t.evG B (logPrime p)).push (l.kernel (logPrime p) f') = ⊤ := by
  have hw := (logPrime_pos p).le
  have h := congrArg (t.evG B (logPrime p)).push (move_sup v hb mf mg disj per).1
  have ep : (t.evG B (logPrime p)).Epic :=
    v.tape.evG_epic v.mem ((mul_le_mul_of_nonneg_right small hw).trans (one_mul _).le)
  rwa [Mor.push_sup, v.label.kernel_profile v.tape hw, Mor.push_ker, sup_bot_eq,
    Mor.push_top, ep.range] at h

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
