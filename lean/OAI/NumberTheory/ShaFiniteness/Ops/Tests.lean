module

public import OAI.NumberTheory.ShaFiniteness.Ops.Stable

/-!
# The comparison: mixed and energy estimates

We consider a grading by the price of a tuple `Q`. The tuple need
not be simple — the bins in this grading may have come from a
sequence of approximations. We prove the mixed and energy estimates
from test inequalities at the final grading:

* Fresh simple experiment. Test on level cuts of the *original*
  price of the experiment (`MixedTest`). This gives a lower bound
  on surplus with both the original tuple and the twist price terms.
* Same experiment when twisting at the main prime. Test instead on
  level cuts of the *joint* price (`JointTest`). This leads to
  `energy`, using also the estimate from `Stable` on the cross term
  in the square of the cone-sum.

Both arguments pass to possibly nonsimple experiments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Model
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Ops Filter Topology

variable [TapeTheory] [FlagTheory.{1}] {D : Script}
    {S : Model D} {e : ℕ ↪ ℕ}
    {p q : Nat.Primes}

def joint (S : Model D) (Q R : VPlace D.K p → S.State) : S.State :=
  S.price (fun v => cadd (Q v) (R v))

namespace Grading

variable (f : S.Grading e)

def MixedTest (p : Nat.Primes) (Q : VPlace D.K q → S.State) : Prop :=
  ∀ (F : S.Fresh e p) (t : ℝ),
    let a := ind (cut (S.price F.Q) t)
    pair (S.price F.Q) a + S.pay Q a ≤
      pair (f.Y F.Q) (f.allG a) + pair (S.price Q) a

def JointTest (Q : VPlace D.K p → S.State) : Prop :=
  ∀ (F : S.Fresh e p) (t : ℝ),
    let a := ind (cut (S.joint Q F.Q) t)
    pair (S.joint Q F.Q) a ≤
      pair (f.Y F.Q) (f.allG a) + pair (S.price Q) a

private lemma allG_top : f.allG (ind ⊤) = ind ⊤ := by
  unfold allG pushF
  rw [f.grade.toPush.push_ind, f.grade.top]

variable {f}

@[elab_as_elim]
private lemma of_fresh (c : VPlace D.K p → Chamber)
    {motive : (VPlace D.K p → S.State) → Prop} (hc : IsClosed {x | motive x})
    (h : ∀ F : S.Fresh e p, motive F.Q) :
    motive (S.input e c) := by
  let r (n : ℕ) (v) := (Levels.approx n).round (S.input e c v)
  have lim : Tendsto r atTop (𝓝 (S.input e c)) :=
    tendsto_pi_nhds.mpr fun _ => Levels.tendsto_round_approx _
  refine hc.mem_of_tendsto lim (.of_forall fun n => ?_)
  obtain ⟨F,hF⟩ := S.exists_fresh e p c (Levels.approx n)
  exact (show F.Q = r n from hF) ▸ h F

variable [PriceTheory] (hp : Unram D.K p)
include hp

lemma MixedTest.lower (hq : Unram D.K q) {Q : VPlace D.K q → S.State}
    (h : f.MixedTest p Q) (c : VPlace D.K p → Chamber) :
    let R := S.input e c
    size (S.price R) ^ 2 + S.pay Q (S.price R) ≤
      pair (f.Y R) (f.allG (S.price R)) + pair (S.price Q) (S.price R) := by
  dsimp only
  have cp := S.continuous_price hp
  have cy := f.continuous_Y hp
  have ca := f.continuous_allG
  refine of_fresh c (isClosed_le (by unfold FS.pay; fun_prop) (by fun_prop)) (fun F => ?_)
  rw [← pair_self]
  have lp : Layered (S.pay Q) :=
    Layered.sum fun _ _ => (Layered.pair_right _).const_mul _
  have ly : Layered (fun x => pair (f.Y F.Q) (f.allG x)) :=
    (Layered.pair_right _).comp_push f.grade.toPush
  refine ((Layered.pair_right _).add lp).le (ly.add (Layered.pair_right _)) ?_
    (S.price F.Q) (h F)
  rw [f.allG_top]
  simp only [FS.pay, ind_top, pair_anchor, one_mul, f.len_Y hp, S.len_price hq]

lemma JointTest.lower {Q : VPlace D.K p → S.State} (h : f.JointTest Q)
    (c : VPlace D.K p → Chamber) :
    let R := S.input e c
    let z := S.joint Q R
    size z ^ 2 ≤ pair (f.Y R) (f.allG z) + pair (S.price Q) z := by
  dsimp only
  have cp := S.continuous_price hp
  have cj : Continuous (S.joint Q) := by unfold joint; fun_prop
  have cy := f.continuous_Y hp
  have ca := f.continuous_allG
  refine of_fresh c (isClosed_le (by fun_prop) (by fun_prop)) (fun F => ?_)
  rw [← pair_self]
  have ly : Layered (fun x => pair (f.Y F.Q) (f.allG x)) :=
    (Layered.pair_right _).comp_push f.grade.toPush
  refine (Layered.pair_right _).le (ly.add (Layered.pair_right _))
    ?_ (S.joint Q F.Q) (h F)
  rw [f.allG_top]
  simp only [ind_top, pair_anchor, one_mul, joint, f.len_Y hp, S.len_price hp,
    len_cadd, mul_add, Finset.sum_add_distrib]
  exact add_comm ..

variable {M : Menu} {H : S.states}

lemma Stable.energy {Q : VPlace D.K p → S.State}
    (k : f.Stable M (S.price Q) H) (h : f.JointTest Q) (c : VPlace D.K p → Chamber) :
    size (S.joint Q (S.input e c)) ^ 2 ≤
      size (f.Y (S.input e c)) ^ 2 + size (S.price Q) ^ 2 := by
  let R := S.input e c
  let z := S.joint Q R
  let l := S.price Q
  let y := f.Y R
  let a := cadd y (f.allG l)
  have lo : size z ^ 2 ≤ pair a (f.allG z) :=
    (h.lower hp c).trans ((add_le_add le_rfl (f.le_pair l z)).trans (pair_cadd ..))
  calc
    size z ^ 2 ≤ size a ^ 2 := by
      have d := dist_sq_eq a (f.allG z)
      rw [f.size_allG] at d
      linarith [sq_nonneg (dist a (f.allG z))]
    _ ≤ size y ^ 2 + size l ^ 2 := by
      rw [show a = cadd y (f.allG l) from rfl, size_sq_cadd, f.size_allG]
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (k.pair_nonpos hp c))

lemma Stable.surplus_lower (hq : Unram D.K q) {Q : VPlace D.K q → S.State}
    (k : f.Stable M (S.price Q) H) (h : f.MixedTest p Q)
    (c : VPlace D.K p → Chamber) :
    S.pay Q (S.price (S.input e c)) - pair (S.price Q) (S.price (S.input e c)) ≤
      (k.comp hp).surplus e c := by
  rw [k.surplus]
  linarith [h.lower hp hq c]

theorem Stable.auxiliary (hq : Unram D.K q) {x : S.State}
    (k : f.Stable M (S.price (p := q) fun _ => x) H)
    (h : f.MixedTest p (q := q) (fun _ => x)) :
    (k.comp hp).Auxiliary e x where
  lower c := by
    have lo := k.surplus_lower hp hq h c
    rw [FS.pay, ← Finset.sum_mul, VPlace.sum_weight, one_mul] at lo
    exact lo

theorem Stable.main {d : VPlace D.K p → Chamber}
    (hd : ∀ v, (d v).On (Set.range e)ᶜ)
    (k : f.Stable M (S.price (S.meter.eval ∘ d)) H)
    (h : f.MixedTest p (S.meter.eval ∘ d))
    (j : f.JointTest (S.meter.eval ∘ d)) :
    (k.comp hp).Main e d where
  lower c := by
    rw [← zero_sub]
    refine le_trans (sub_le_sub ?_ le_rfl) (k.surplus_lower hp hp h c)
    refine Finset.sum_nonneg fun v _ => mul_nonneg v.weight_pos.le ?_
    rw [pair_comm]
    refine le_trans (Finset.sum_nonneg ?_) (S.support_lives hp _ (S.cheap_eval (d v)))
    exact fun u _ => mul_nonneg u.weight_pos.le
      (S.meter.pair_eval_disjoint ((c u).rename_range e) (hd v) disjoint_compl_right).ge
  energy c := by
    let Q := S.meter.eval ∘ d
    let R := S.input e c
    have lo := k.energy hp j c
    rw [WProd.size_sq_get (f.Y _), f.get_Y] at lo
    simp_rw [f.atom]
    change size (S.price (fun v => cadd (R v) (Q v))) ^ 2 ≤ _
    rw [funext fun v => cadd_comm (R v) (Q v)]
    exact lo

end Grading
end OAI.NumberTheory.ShaFiniteness.Model
