module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bath
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortPi
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Repeated flags and ports

Packing a row of flags corresponds to independent summation. It preserves
pointwise addition; on Gaussian flags the variances add. And the heating
or cooling of a repeated port is exactly a pack.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {A B C : Alphabet} {S : Static} (T : Thermal S) {m n : ℕ}

namespace Coil

lemma card (A : Alphabet) (n : ℕ) : Nat.card (Coil A n) = Nat.card A ^ n := by
  change Nat.card (Fin n → A) = _
  rw [Nat.card_fun, Nat.card_fin]

lemma mass (A n) : T.mass (Coil A n) = n * (T.mass A) := by
  unfold Thermal.mass
  rw [card, Nat.cast_pow, Real.log_pow]
  ring

/-- Repeated port. -/
abbrev repeatPort (p : Port A B) (n : ℕ) : Port (Coil A n) (Coil B n) := Port.pi (fun _ => p)

lemma apart {p : Port A C} {q : Port B C} (h : p.Apart q) (n) :
    (repeatPort p n).Apart (repeatPort q n) :=
  fun _ _ _ => funext fun _ => h ..

lemma off {p : Port A C} {q : Port B C} (h : p.Off q) (n) :
    (repeatPort p n).Off (repeatPort q n) :=
  fun _ _ => funext fun _ => h ..

lemma cons_repeatPort (p : Port A B) (n : ℕ) :
    (cons A n).port.trans (repeatPort p (n+1)) =
      (p.prod (repeatPort p n)).trans (cons B n).port := by
  apply Port.ext
  intro x y
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma pack_nil (f : Fin 0 → S.Flag A) : pack f = 0 := by rw [pack]

lemma pack_succ (f : Fin (n+1) → S.Flag A) :
    pack f = S.run (cons A n).port
      (S.screen.adjoin (f 0) (pack (fun i => f i.succ))) := by rw [pack]; rfl

lemma pack_zero : pack (fun _ : Fin n => (0 : S.Flag A)) = 0 := by
  induction n with
  | zero => rw [pack_nil]
  | succ n ih =>
    rw [pack_succ, ih, Screen.adjoin_zero]
    simp

lemma pack_add (f g : Fin n → S.Flag A) :
    pack f + pack g = pack (fun i => f i + g i) := by
  induction n with
  | zero => simp [pack_nil]
  | succ n ih =>
    rw [pack_succ, pack_succ, pack_succ, ← Rack.run_add]
    apply congrArg (S.run _)
    rw [← Screen.adjoin_add, ih]

lemma hum_pack {f : Fin n → S.Flag A} {v : Fin n → ℝ} (h : ∀ i, Hum (f i) (v i)) :
    Hum (pack f) (∑ i, v i) := by
  induction n with
  | zero => simpa only [pack_nil, Finset.univ_eq_empty, Finset.sum_empty] using (Hum.zero (by simp))
  | succ n ih =>
    rw [pack_succ, Fin.sum_univ_succ]
    exact ((h 0).lace (ih (fun i => h i.succ))).run _

lemma pack_tag (p : Port A B) (n : ℕ) (t) :
    pack (fun _ => T.tag p t) = T.tag (repeatPort p n) t := by
  induction n with
  | zero =>
    let : Subsingleton (Coil A 0) := inferInstanceAs (Subsingleton (Fin 0 → A))
    rw [pack_nil, T.tag_trivial]
  | succ n ih =>
    rw [pack_succ, ih, ← T.tag_prod, T.run_tag, ← cons_repeatPort, T.tag_pre]

end Coil

namespace Reel
variable (e : Reel A n)

/-- Same chip port on each chip. -/
def spool (p : Port B e.Chip) : Port (Coil B n) A :=
  (Coil.repeatPort p n).trans e.enc.symm.port

@[simp] lemma spool_get (p : Port B e.Chip) (x : A) (i : Fin n) :
    (e.spool p).get x i = p.get (e.enc x i) := rfl

@[simp] lemma enc_spool_put (p : Port B e.Chip) (x : A) (y : Coil B n) (i : Fin n) :
    e.enc ((e.spool p).put x y) i = p.put (e.enc x i) (y i) := by
  rw [spool, Port.put_trans, Port.put_port, Lab.Gate.apply_symm_apply]
  rfl

lemma spool_trans (p : Port B C) (q : Port C e.Chip) :
    e.spool (p.trans q) = (Coil.repeatPort p n).trans (e.spool q) := rfl

lemma apart {p : Port B e.Chip} {q : Port C e.Chip} (h : p.Apart q) :
    (e.spool p).Apart (e.spool q) :=
  (Coil.apart h n).post _

lemma off {p : Port B e.Chip} {q : Port C e.Chip} (h : p.Off q) :
    (e.spool p).Off (e.spool q) :=
  (Coil.off h n).post _

lemma mass : T.mass A = n * (T.mass e.Chip) := by
  rw [T.mass_gate e.enc, Coil.mass]

lemma pack_add (f g : Fin n → S.Flag e.Chip) :
    e.pack f + e.pack g = e.pack (fun i => f i + g i) := by
  unfold pack
  rw [← Rack.run_add, Coil.pack_add]

lemma hum_pack {f : Fin n → S.Flag e.Chip} {v : Fin n → ℝ} (h : ∀ i, Hum (f i) (v i)) :
    Hum (e.pack f) (∑ i, v i) :=
  (Coil.hum_pack h).run _

lemma tag_spool (p : Port B e.Chip) (t) :
    T.tag (e.spool p) t = e.pack (fun _ => T.tag p t) := by
  rw [pack, Coil.pack_tag, T.run_tag]; rfl

lemma tag_spool_refl (t) :
    T.tag (e.spool (.refl _)) t = T.heat A t :=
  T.tag_gate e.enc.symm t

lemma heat (t) : T.heat A t = e.pack (fun _ => T.heat _ t) := by
  rw [← e.tag_spool_refl, tag_spool, T.tag_refl]

lemma temp_nonneg (i : Fin n) : 0 ≤ temp i := by
  have : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold temp
  linarith

lemma temp_le (i : Fin n) : temp i ≤ n := by
  unfold temp
  linarith [Nat.cast_nonneg (α:=ℝ) i.val]

@[simp] lemma temp_zero (n) : temp (0 : Fin (n+1)) = n := by simp [temp]

@[simp] lemma temp_succ (i : Fin n) : temp i.succ = temp i := by
  simp only [temp, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

end Reel

namespace Thermal
variable (e : Reel A n)

/-- Bath variance. -/
def lagVar : ℝ := ∑ i : Fin n, Reel.temp i ^ 2 * T.mass e.Chip

lemma hum_lag : Hum (T.lag e) (T.lagVar e) :=
  e.hum_pack (fun _ => T.hum_heat ..)

lemma lagVar_le : T.lagVar e ≤ (n:ℝ)^2 * T.mass A := by
  rw [lagVar, e.mass, mul_left_comm]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Reel.temp_nonneg i) (Reel.temp_le i) 2)
      (T.mass_nonneg e.Chip))

lemma lag_cycle (s t) :
    T.lag e + T.heat A s + T.heat A t = T.lag e + T.heat A (s+t) := by
  simp only [lag, e.heat, Reel.pack_add, T.add, add_assoc]

lemma pair_lag_spool (p : Port B e.Chip) (t) :
    (T.lag e).pair (T.tag (e.spool p) t) = ∑ i : Fin n, Reel.temp i * t * T.mass B := by
  apply (T.hum_lag e).pair_of_add (T.hum_tag _ _)
  rw [lag, Reel.tag_spool, Reel.pack_add]
  convert e.hum_pack (fun i => T.hum_heat_tag p (Reel.temp i) t) using 1
  rw [lagVar, Coil.mass, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma safe_lag_spool (p : Port B e.Chip) (t) :
    (T.tag (e.spool p) t).pair (T.lag e) +
    (T.tag (e.spool p) (-t)).pair (T.lag e) = 0 := by
  simp only [Score.pair_comm _ (T.lag e).toScore, pair_lag_spool, mul_neg, neg_mul,
    Finset.sum_neg_distrib, add_neg_cancel]

lemma safe_lag (t) :
    (T.heat A t).pair (T.lag e) + (T.heat A (-t)).pair (T.lag e) = 0 := by
  simpa only [Reel.tag_spool_refl] using T.safe_lag_spool e (.refl _) t

end Thermal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
