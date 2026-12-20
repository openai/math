module

public import OAI.NumberTheory.ShaFiniteness.Tape.Register.Pile

/-!
# Periodic trains on the tape

Periodic propagation of a cut of sections, repeating it at a fixed pitch
using the q-shift up to the width of the slot, then passing to the limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D}

open Trains

variable (t : Tape S) [t.Register] (q : Nat.Primes) (p : ℝ) {d d' : ℝ}

/-- Periodic train (the starting cut need not fit in the pitch). -/
def train (U : (S.V d).obj.Cut) : t.Cut :=
  t.take fun n => pile q p (S.long n) U ⌊(n+1:ℝ)/p⌋₊

lemma train_sup (U V : (S.V d).obj.Cut) :
    t.train q p (U ⊔ V) = t.train q p U ⊔ t.train q p V := by
  simp_rw [train, pile_sup]
  exact t.take_sup ..

@[simp] lemma train_bot (d) : t.train q p (d := d) ⊥ = ⊥ := by
  simp_rw [train, pile_bot]
  exact t.take_bot

lemma train_mono : Monotone (t.train q p (d := d)) :=
  fun _ _ h => sup_eq_right.mp ((t.train_sup ..).symm.trans (congrArg _ (sup_eq_right.mpr h)))

lemma train_send (U : (S.V d).obj.Cut) {f : D.R} (hf : f.Good D.n)
    (hw : d + f.cost D.n ≤ d') :
    t.train q p ((S.send f d d').map U) = (t.act f).map (t.train q p U) := by
  simp_rw [train, pile_send _ _ _ _ hf hw]
  exact t.take_act hf.rat _

private theorem long_tends : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma take_constant (U : (S.V d).obj.Cut) :
    t.take (fun n => (S.ev (S.long n) d).map U) = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [Stage.Obj.Cut.len_bot]
  symm; apply t.len_take
  refine (tendsto_const_nhds.div_atTop long_tends (a := len U)).congr' ?_
  filter_upwards [long_tends.eventually (eventually_ge_atTop d)] with n hn
  rw [Hom.len_map_of_injective (S.inj _ (by rwa [S.long_width]))]

lemma len_act_pow (X : t.Cut) :
    len ((t.act (D.pow q p)).map X) = len X :=
  Hom.len_map_of_injective (t.act_scalar_bijective (D.rat_pow ..)
    (D.scalar_pow ..) (D.pow_ne_zero _ _)).1 X

lemma train_shift (U : (S.V d).obj.Cut) :
    (t.act (D.pow q p)).map (t.train q p U) = t.train q p U := by
  symm
  refine eq_of_len_eq ?_ (t.len_act_pow ..).symm
  rw [← bot_sup_eq ((t.act _).map _), ← t.take_constant U, train,
    ← t.take_act (D.rat_pow ..), ← t.take_sup]
  exact t.take_mono fun n => pile_mono q p (S.long n) U (Nat.le_succ _)

variable {p}

private lemma fit (hp : 0 < p) (n : ℕ) :
    ↑⌊(n+1:ℝ)/p⌋₊ * p ≤ n+1 :=
  (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))

lemma train_le_generic (hp : 0 < p) (hd : d ≤ p) {U : (S.V d).obj.Cut}
    {T} (hT : S.Module T) (hU : U ≤ T d) :
    t.train q p U ≤ t.generic T := by
  refine t.take_mono fun n => ?_
  obtain ⟨V,hV,e,-⟩ := pile_model q (S.long n) hp.le hd hT hU ⌊(n+1:ℝ)/p⌋₊
  rw [← e, ← S.ev_send_one _ (fit hp n), Hom.comp_map]
  exact Hom.map_mono _ ((Hom.map_mono _ hV).trans (hT.one (fit hp n)))

lemma len_train (hp : 0 < p) (hd : d ≤ p) (U : (S.V d).obj.Cut) :
    len (t.train q p U) = len U / p := by
  apply t.len_take
  have h := (tendsto_nat_floor_div_atTop.comp
    (long_tends.atTop_div_const hp)).mul_const (len U / p)
  rw [one_mul] at h
  refine h.congr fun n => ?_
  obtain ⟨V,-,e,l⟩ := pile_model q (S.long n) hp.le hd
    (U := U) S.module_top le_top ⌊(n+1:ℝ)/p⌋₊
  rw [← e, Hom.len_map_of_injective (S.inj _ (by rw [S.long_width]; exact fit hp n)),
    l, Function.comp_apply]
  field_simp

end OAI.NumberTheory.ShaFiniteness.Tape
