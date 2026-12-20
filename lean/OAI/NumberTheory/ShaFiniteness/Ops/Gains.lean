module

public import OAI.NumberTheory.ShaFiniteness.Ops.Price
public import OAI.NumberTheory.ShaFiniteness.Ops.Heat

/-!
# Gain in degree with a charge

Apply the local heater analysis to the tape of a folded square. For a
simple tuple of state flags the lattice modification is realized by grid
charges up to shift; the resulting (shift corrected) gain in degree is
grid independent.

* `gain`: gain, on top of arbitrary prior history
* `bid`: for empty prior history, resulting degree

The gain on the full object equals average score trace. On cuts in the
state lattice the gain is bounded below by average score pairing with
the indicator. Gains have increasing differences and shift rules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

lemma AllVPlace.sum_above {K : Type} [Field K] [NumberField K]
    (p : Nat.Primes) {f : AllVPlace K → ℝ} (h : ∀ v, v.1 ≠ p → f v = 0) :
    ∑ᶠ v, f v = ∑ v, f ⟨p,v⟩ := by
  let e : VPlace K p ↪ AllVPlace K := ⟨fun v => ⟨p,v⟩, fun _ _ h => by simpa using h⟩
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map e), Finset.sum_map]
  · rfl
  · rintro ⟨q,v⟩ hv
    have : q = p := by_contradiction fun ne => hv (h _ ne)
    subst q
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

namespace Tape
variable {D : Script} {S : Square D} (t : Tape S)
  (g : Levels) {p : Nat.Primes}
  (f : VPlace D.K p → Fin g.n → t.Cut)

lemma lat_burst (i B) (v : VPlace D.K p) :
    t.lat (g.burst f i ++ B) ⟨p,v⟩ =
      (t.red ⟨p,v⟩ (f v i)).move (g.jump i) (t.lat B ⟨p,v⟩) := by
  classical
  obtain ⟨_,_,he,ha,hb⟩ := g.burst_split f i v
  rw [he, List.append_assoc, t.lat_append _ ha, List.cons_append,
    t.lat_cons, ite_eq_left (g.step_v f v i), t.lat_append _ hb, Levels.step_X, Levels.step_d]

end Tape

namespace FS
variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : FS D)

def heater (v : AllVPlace D.K) : Heater S.State (S.tape.vert v) where
  red X := S.tape.red v (X : S.states).val
  mono X Y := S.tape.red_mono v (S.adm X) (S.adm Y)
  rank X := S.tape.rank_red v (S.adm X)
  top := S.tape.red_top v
  bot := S.tape.red_bot v

variable {p : Nat.Primes} {g : Levels}
variable {Q R : VPlace D.K p → S.State}

lemma lat_charges (h : ∀ v, g.Supports (Q v)) (B) (v : VPlace D.K p) :
    S.tape.lat (S.charges g Q ++ B) ⟨p,v⟩ =
      ((S.heater ⟨p,v⟩).heat (Q v) (S.tape.lat B ⟨p,v⟩)).down g.hi := by
  rw [charges_eq, Levels.rounds, ← (S.heater _).run_eq (h v)]
  generalize Fin.last g.n = i
  induction i using Fin.induction with
  | zero => rw [Levels.rush_zero, List.nil_append, Heater.run_zero]
  | succ i ih =>
    rw [Levels.rush_succ, List.append_assoc, S.tape.lat_burst, ih, Heater.run_succ]
    rfl

lemma lat_charges_else (g : Levels) (Q : VPlace D.K p → S.State) (B) {v}
    (hv : v.1 ≠ p) :
    S.tape.lat (S.charges g Q ++ B) v = S.tape.lat B v :=
  S.tape.lat_append _ ((S.charges_at g Q).imp fun _ hw h => hv (h ▸ hw))

def rise (Q : VPlace D.K p → S.State) (B : S.tape.Hist) (X : S.tape.Cut)
    (v : VPlace D.K p) : ℝ :=
  (S.tape.red ⟨p,v⟩ X).idx
    ((S.heater ⟨p,v⟩).heat (Q v) (S.tape.lat B ⟨p,v⟩)) (S.tape.lat B ⟨p,v⟩)

def gain (Q : VPlace D.K p → S.State) (B : S.tape.Hist) (X : S.tape.Cut) : ℝ :=
  ∑ v, v.weight * S.rise Q B X v

def bid (Q : VPlace D.K p → S.State) (X : S.tape.Cut) : ℝ :=
  S.tape.deg [] X + S.gain Q [] X

variable {X Y : S.tape.Cut}

omit [FlagTheory] in
private lemma idx_dip (hX : S.tape.Adm X) (v K L s) :
    (S.tape.red v X).idx (K.down s) L =
      (S.tape.red v X).idx K L - s * len X := by
  rw [← (S.tape.red v X).idx_add K (K.down s) L,
    Tower.Sub.idx_down, S.tape.rank_red _ hX, mul_comm]
  ring

lemma gain_eq (h : ∀ v, g.Supports (Q v)) (B) (hX : S.tape.Adm X) :
    S.tape.deg B X + S.gain Q B X =
      S.tape.deg (S.charges g Q ++ B) X + g.hi * len X := by
  have hh := S.tape.deg_sub (S.charges g Q ++ B) B X
  rw [AllVPlace.sum_above p] at hh
  · simp only [S.lat_charges h, S.idx_dip hX, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, VPlace.sum_weight, one_mul] at hh
    unfold gain rise
    linarith
  · intro v hv
    rw [S.lat_charges_else _ _ _ hv, Tower.Sub.idx_self, mul_zero]

lemma bid_eq (h : ∀ v, g.Supports (Q v)) (hX : S.tape.Adm X) :
    S.bid Q X = S.tape.deg (S.charges g Q) X + g.hi * len X := by
  rw [bid, S.gain_eq h _ hX, List.append_nil]

lemma le_gain (h : ∀ v, Simple (Q v)) (B) (X : S.states) :
    ∑ v, v.weight * pair (Q v) (indic X) ≤ S.gain Q B X :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    ((S.heater ⟨p,v⟩).le_idx (h v) _ _) v.weight_pos.le

lemma gain_top (h : ∀ v, Simple (Q v)) (B) :
    S.gain Q B ⊤ = ∑ v, v.weight * len (Q v) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rise, S.tape.red_top, Tower.Sub.idx_top, Heater.idx_heat _ (h v)]

lemma bid_top (h : ∀ v, Simple (Q v)) :
    S.bid Q ⊤ = ∑ v, v.weight * len (Q v) := by
  rw [bid, S.tape.deg_nil, S.tape.ht_top, neg_zero, zero_add, S.gain_top h]

lemma bid_zero : S.bid (p := p) 0 X = S.tape.deg [] X := by
  simp [bid, gain, rise, Heater.heat_zero]

lemma gain_shift (h : ∀ v, Simple (Q v)) (r : VPlace D.K p → ℝ)
    (B) (hX : S.tape.Adm X) :
    S.gain (fun v => shift (Q v) (r v)) B X =
      S.gain Q B X + (∑ v, v.weight * r v) * len X := by
  rw [gain, gain, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rise, rise, Heater.heat_shift _ (h v), S.idx_dip hX]
  ring

lemma bid_shift (h : ∀ v, Simple (Q v)) (r : VPlace D.K p → ℝ) (hX : S.tape.Adm X) :
    S.bid (fun v => shift (Q v) (r v)) X =
      S.bid Q X + (∑ v, v.weight * r v) * len X := by
  rw [bid, bid, S.gain_shift h r _ hX, add_assoc]

lemma rel_gain_le (h : ∀ v, Simple (Q v)) (k : ∀ v, Simple (R v)) (le : Q ≤ R)
    (B) (hX : S.tape.Adm X) (hY : S.tape.Adm Y) (hxy : X ≤ Y) :
    S.gain Q B Y - S.gain Q B X ≤ S.gain R B Y - S.gain R B X := by
  suffices S.gain R B X - S.gain Q B X ≤ S.gain R B Y - S.gain Q B Y by linarith
  unfold gain
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
  have sub (X) :
      S.rise R B X v - S.rise Q B X v =
      (S.tape.red ⟨p,v⟩ X).idx
        ((S.heater ⟨p,v⟩).heat (R v) (S.tape.lat B ⟨p,v⟩))
        ((S.heater ⟨p,v⟩).heat (Q v) (S.tape.lat B ⟨p,v⟩)) :=
    (sub_eq_iff_eq_add).mpr (Tower.Sub.idx_add ..).symm
  rw [sub, sub]
  exact Tower.Sub.idx_mono (S.tape.red_mono _ hX hY hxy)
    (Heater.heat_mono _ (h v) (k v) (le v) le_rfl)

lemma rel_bid_le (h : ∀ v, Simple (Q v)) (k : ∀ v, Simple (R v)) (le : Q ≤ R)
    (hX : S.tape.Adm X) (hY : S.tape.Adm Y) (hxy : X ≤ Y) :
    S.bid Q Y - S.bid Q X ≤ S.bid R Y - S.bid R X := by
  unfold bid
  linarith [S.rel_gain_le h k le [] hX hY hxy]

end FS
end OAI.NumberTheory.ShaFiniteness
