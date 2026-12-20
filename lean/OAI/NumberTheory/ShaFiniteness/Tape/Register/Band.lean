module

public import OAI.NumberTheory.ShaFiniteness.Tape.Register.Train

/-!
# Periodic bands of arbitrary width

The radial splitting and finite speed properties used in coloring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D}

variable (t : Tape S) [t.Register] (q : Nat.Primes) (p : ℝ) {d d' : ℝ}

/-- Band starting at a, of width d and period p. -/
def band (a d : ℝ) : t.Cut :=
  (t.act (D.pow q a)).map (t.train q p (d := d) ⊤)

lemma band_period (a d) : t.band q p (a+p) d = t.band q p a d := by
  rw [band, D.pow_add, t.act_mul (D.rat_pow ..) (D.rat_pow ..), Hom.mul_map, t.train_shift]
  rfl

lemma band_shift (a b d) :
    (t.act (D.pow q b)).map (t.band q p a d) = t.band q p (a+b) d := by
  rw [band, ← Hom.mul_map, ← t.act_mul (D.rat_pow ..) (D.rat_pow ..), ← D.pow_add, add_comm b]
  rfl

/-- The propagation speed bound. -/
lemma band_spread (a) {f : D.R} (hf : f.Good D.n) (hw : d + f.cost D.n ≤ d') :
    (t.act f).map (t.band q p a d) ≤ t.band q p a d' := by
  rw [band, ← Hom.mul_map, (t.act_commute hf.rat (D.rat_pow ..)
    ((D.scalar_pow ..).commute _).symm).eq, Hom.mul_map, ← t.train_send _ _ _ hf hw]
  exact Hom.map_mono _ (t.train_mono q p le_top)

lemma band_zero (a) : t.band q p a 0 = ⊥ := by
  rw [band, S.bot_V le_rfl ⊤, train_bot, Hom.map_bot]

lemma band_split (a) (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    t.band q p a (d+d') = t.band q p a d ⊔ t.band q p (a+d) d' := by
  rw [band, ← S.radix_sup q hd hd' rfl, train_sup, Hom.map_sup, ← Hom.map_top, ← Hom.map_top,
    t.train_send _ _ _ Op.good_one (D.wc_one (by simpa)), t.act_one, Hom.one_map,
    t.train_send _ _ _ (D.good_pow q hd) (D.wc_pow q hd (add_comm ..).le), ← Hom.mul_map,
    ← t.act_mul (D.rat_pow ..) (D.rat_pow ..), ← D.pow_add]
  rfl

lemma band_bound {a} (hd : 0 ≤ d) {k : ℕ} {X}
    (h : ∀ i : ℕ, i < k → t.band q p (a+i*d) d ≤ X) :
    t.band q p a (k*d) ≤ X := by
  induction k with
  | zero => simp [band_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, t.band_split q p _ (by positivity) hd]
    exact sup_le (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

variable {p}

lemma len_band (a) (hp : 0 < p) (h : d ≤ p) (hd : 0 ≤ d) :
    len (t.band q p a d) = d / p := by
  rw [band, t.len_act_pow, t.len_train q hp h]
  exact congrArg (· / p) (S.V_vol_eq hd)

lemma band_full (a) (hp : 0 < p) : t.band q p a p = ⊤ :=
  eq_of_len_eq le_top (((t.len_band q a hp le_rfl hp.le).trans
    (div_self hp.ne')).trans t.total_cut.symm)

lemma band_inf_cheap [t.Saturation] (a) (hp : 0 < p) (h : d ≤ p) (hd : 0 ≤ d)
    {X} (hX : t.Cheap X) :
    len (t.band q p a d) * len X ≤ len (t.band q p a d ⊓ X) := by
  have sub := (t.train_le_generic q hp h (t.module_sat X) le_rfl).trans (t.generic_sat_le X)
  have e : (t.act (D.pow q a)).map (t.train q p (t.sat X d)) ≤ t.band q p a d ⊓ X :=
    le_inf (Hom.map_mono _ (t.train_mono q p le_top)) ((Hom.map_mono _ sub).trans
      (t.stable_scalar (D.rat_pow ..) (D.scalar_pow ..) hX.adm))
  simpa only [t.len_act_pow, t.len_train q hp h, t.len_sat_cheap hX hd,
    t.len_band q a hp h hd, div_mul_eq_mul_div] using len_mono e

end OAI.NumberTheory.ShaFiniteness.Tape
