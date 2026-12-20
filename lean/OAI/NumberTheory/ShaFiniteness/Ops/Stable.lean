module

public import OAI.NumberTheory.ShaFiniteness.Ops.Grading
public import OAI.NumberTheory.ShaFiniteness.Ops.Recharge

/-!
# The comparison: upper estimate

At a grading formed using price `l`, we want that the graded `l` pairs
nonpositively with freshly priced atoms in the graded target. We
ask that each level of the graded flag have a cheap complement
mixing with the graded chamber levels — such complements will be
produced by bin masks.

`Stable` collects this condition, the budgets and splitting. They
are used here for the upper estimate of the comparison. The other
requirements (giving the mixed and energy estimates) follow in
`Tests`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Model
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Ops

variable [TapeTheory] [FlagTheory.{1}] {D : Script}

def input (S : Model D) (e : ℕ ↪ ℕ) {p : Nat.Primes}
    (c : VPlace D.K p → Chamber) : VPlace D.K p → S.State :=
  S.meter.eval ∘ readdr e c

lemma ch_input (S : Model D) (e : ℕ ↪ ℕ) {p : Nat.Primes}
    (c : VPlace D.K p → Chamber) (v) :
    S.meter.Ch (Set.range e) (S.input e c v) :=
  S.meter.ch_eval ((c v).rename_range e)

namespace Grading

variable {S : Model D} {e : ℕ ↪ ℕ} (f : S.Grading e)
variable {p : Nat.Primes}

/-- Price in one output after pushing the experiment. -/
def localY (R : VPlace D.K p → S.State) (i : Bool) :=
  (f.out i).price (f.G i ∘ R)

def Y (R : VPlace D.K p → S.State) : f.X := WProd.join (f.localY R)

lemma get_Y (R : VPlace D.K p → S.State) :
    WProd.get (f.Y R) = f.localY R := WProd.get_join _

lemma rhs (R : VPlace D.K p → S.State) (x) :
    pair (f.Y R) (f.allG x) = ∑ i, f.wt i * pair (f.localY R i) (f.G i x) := by
  rw [WProd.pair_get]
  simp_rw [get_Y, get_allG]
  rfl

structure Stable (M : Menu) (l : S.State) (H : S.states) : Prop where
  menu (i) : M ≤ (f.out i).menu
  fees (b : Fee D) (hv : b.Valid M) :
    ∑ i, f.wt i * (f.out i).fee b ≤ S.fee b
  split (a) : len (H ⊓ a) = len H * len (f.g true a)
  mask (i t) : ∃ b, IsCompl (f.g i (cut l t)) b ∧ (f.out i).Cheap b ∧
    ∀ ⦃u⦄, S.meter.Level (Set.range e) u →
      len (f.g i u ⊓ b) = len (f.g i u) * len b

variable [PriceTheory] (hp : Unram D.K p)

include hp

lemma continuous_Y : Continuous (f.Y (p := p)) :=
  WProd.continuous_join.comp (continuous_pi fun i =>
    ((f.out i).continuous_price hp).comp (continuous_pi fun v =>
      (f.continuous_G i).comp (continuous_apply v)))

lemma len_Y (R : VPlace D.K p → S.State) :
    len (f.Y R) = len (S.price R) := by
  rw [WProd.len_get, f.get_Y, S.len_price hp]
  calc
    _ = ∑ i, ∑ v, v.weight * (f.wt i * len (f.G i (R v))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [localY, (f.out i).len_price hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, f.len_G]

lemma atom (M) (i) (c : VPlace D.K p → Chamber) :
    ((f.model i).site hp M).atom c = f.localY (S.input e c) i := by
  change (f.out i).price _ = (f.out i).price _
  exact congrArg _ (funext fun v => f.eval_model i (c v))

lemma len_localY_input (i) (c : VPlace D.K p → Chamber) :
    len (f.localY (S.input e c) i) = 0 := by
  rw [localY, (f.out i).len_price hp]
  refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
  exact (congrArg len (f.eval_model i (c v))).symm.trans ((f.model i).meter.len_eval _)

namespace Stable
variable {f} {M : Menu} {l : S.State} {H : S.states} (h : f.Stable M l H)
include h

lemma pair_nonpos (c : VPlace D.K p → Chamber) :
    pair (f.Y (S.input e c)) (f.allG l) ≤ 0 := by
  rw [f.rhs]
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (f.pos i).le ?_
  have hy := f.len_localY_input hp i c
  refine (Layered.pair_right _).le Layered.zero
    (by simp only [ind_top, pair_anchor, hy, mul_zero]) _ (fun t => ?_)
  rw [f.cut_G]
  obtain ⟨b,k,kb,mix⟩ := h.mask i t
  have r := pair_add_ind_le k (f.localY (S.input e c) i)
  rw [hy, pair_comm, pair_comm (ind b : (f.out i).State)] at r
  refine (le_add_of_nonneg_right ?_).trans r
  rw [localY]
  refine le_trans ?_ ((f.out i).support_cheap hp _ kb)
  apply le_of_eq
  calc
    0 = len ((f.out i).price (f.G i ∘ S.input e c)) * len (indic b) := by
      unfold localY at hy
      rw [hy, zero_mul]
    _ = _ := by
      rw [(f.out i).len_price hp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_assoc]
      refine congrArg _ (pair_eq_prod (f.out i).rate_state _ _ (fun s => ?_)).symm
      rw [Function.comp_apply, f.cut_G, indic, pair_ind, len_ind]
      exact mix ((S.ch_input e c v).level s)

lemma upper (x) (c : VPlace D.K p → Chamber) :
    pair l x ≤ size l * √(∑ i, f.wt i * dist (f.G i x) (f.localY (S.input e c) i) ^ 2) := by
  have d := WProd.dist_sq_get (f.allG x) (f.Y (S.input e c))
  simp_rw [get_Y, get_allG] at d
  calc
    _ ≤ pair (f.allG l) (f.allG x) := f.le_pair ..
    _ ≤ pair (f.allG l) (f.allG x) - pair (f.allG l) (f.Y (S.input e c)) :=
      le_sub_iff_add_le.mpr (add_le_of_nonpos_right ((pair_comm ..).trans_le (h.pair_nonpos hp c)))
    _ ≤ size (f.allG l) * dist (f.allG x) (f.Y (S.input e c)) :=
      (le_abs_self _).trans (abs_pair_sub_right ..)
    _ = _ := by
      rw [size_allG, ← Real.sqrt_sq dist_nonneg (x := dist ..), d]; rfl

omit hp [PriceTheory] in
lemma budget (b : Fee D) :
    ∑ i, f.wt i * (f.model i).budget M b ≤ S.budget M b := by
  by_cases hv : b.Valid M
  · simp_rw [budget_valid _ hv]; exact h.fees b hv
  · simp [budget_invalid _ hv]

omit hp [PriceTheory] in
lemma conditional (x) :
    pair (indic H) x = len H * len (f.G true x) := by
  have eqn (a : S.states) : pair (indic H) (indic a) = len H * len (f.G true (indic a)) := by
    rw [G_indic, indic, indic, indic, pair_ind, len_ind]
    exact h.split _
  exact (Layered.pair_right (indic H)).eq
    ((Layered.len.comp_push (f.g_push true)).const_mul _) (eqn _) x (fun _ => eqn _)

omit hp [PriceTheory] in
def requested (i : Bool) : Requested D M := ⟨f.model i, h.menu i⟩

def comp :
    Comparison (S.site hp M) (fun i => (f.model i).site hp M) l H where
  wt := f.wt
  pos := f.pos
  sum_one := f.sum_one
  budget := h.budget
  g := f.G
  mono i := (f.g_push i).push_mono
  zero i := (f.g_push i).push_zero
  g_shift i := (f.g_push i).push_shift
  g_dil i x a := (f.g_push i).push_dil a x
  g_len := f.len_G
  g_size := f.size_G
  conditional := h.conditional
  upper x c := by
    simp_rw [f.atom]
    exact h.upper hp x c

lemma surplus (c) :
    (h.comp hp).surplus e c =
      pair (f.Y (S.input e c)) (f.allG (S.price (S.input e c))) -
        size (S.price (S.input e c)) ^ 2 := by
  simp only [Comparison.surplus, f.atom, f.rhs]
  rfl

end Stable
end Grading
end OAI.NumberTheory.ShaFiniteness.Model
