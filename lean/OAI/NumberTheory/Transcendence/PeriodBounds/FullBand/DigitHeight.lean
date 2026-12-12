module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.NormalizedBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandIntervals
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop

/-!
# Heights of digit coordinates and step lemmas

Part of *Arithmetic estimates* E8 and G8. (See Grid.Relax for stability of band lengths
under o(r) endpoint movement.) `coord` gives the height of a digit position:
same formula as FlagInterpolation.rung. `coordLo` and `coordHi` similarly.
Credits as usual (including scale API, `FullBand.Trace`, FlagInterpolation).
-/

@[expose] public noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence

end OAI.NumberTheory.Transcendence

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence Schanuel.MovingFlags PeriodBounds LimitStates

variable [PeriodBounds.Digit] {α : Type*} (S : Scale α)

def coord (j : α → ℤ) : Ht S.U :=
  S.eval fun i => j i * Real.log Digit.val

def coordLo (J : α → Region) : Ht S.U := S.coord fun i => (J i).lo

def coordHi (J : α → Region) : Ht S.U := S.coord fun i => (J i).hi

lemma coord_mono {j k} (h : j ≤ᶠ[S.U] k) : S.coord j ≤ S.coord k :=
  S.eval_mono (h.mono fun _ hi => mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr hi) Digit.log_base_pos.le)

lemma coord_lt {j k} (h : S.coord j < S.coord k) : ∀ᶠ i in S.U, j i < k i :=
  by_contra fun n => h.not_ge (S.coord_mono (by simpa [EventuallyLE] using n))

section

variable (j k : α → ℤ)

lemma coord_zero : S.coord (fun _ => 0) = 0 := by simp [coord, eval_zero]

lemma coord_add : S.coord (fun i => j i + k i) = S.coord j + S.coord k := by
  simp [coord, add_mul, eval_add]

lemma coord_neg : S.coord (fun i => -(j i)) = -S.coord j := by
  simp [coord, eval_neg]

lemma coord_sub : S.coord (fun i => j i - k i) = S.coord j - S.coord k := by
  simp only [sub_eq_add_neg, coord_add, coord_neg]

lemma coord_max : S.coord (fun i => max (j i) (k i)) = max (S.coord j) (S.coord k) := by
  simp only [coord, Int.cast_max, max_mul_of_nonneg _ _ Digit.log_base_pos.le, eval_max]

lemma coord_min : S.coord (fun i => min (j i) (k i)) = min (S.coord j) (S.coord k) := by
  rw [← neg_inj, ← coord_neg, neg_inf]
  simp only [neg_inf, coord_max, coord_neg]

lemma coord_eq {x : ℝ} : S.coord j = algebraMap ℝ _ x ↔ S.AtDigit j x := S.eval_tendsto_iff

lemma coord_eq_coord :
    S.coord j = S.coord k ↔ S.AtDigit (fun i => j i - k i) 0 := by
  rw [← coord_eq, map_zero, coord_sub, sub_eq_zero]

end

section

variable (w : Tendsto S.weight S.U (𝓝 0))
include w

lemma coord_const (z : ℤ) : S.coord (fun _ => z) = 0 := by
  rw [← map_zero (algebraMap ℝ _), coord_eq]
  simpa [AtDigit] using w.mul_const (z * Real.log Digit.val)

lemma coord_index (z : α → ℝ) :
    S.coord (fun i => Digit.index (z i)) = S.eval z := by
  refine le_antisymm (S.eval_mono (Eventually.of_forall fun _ => Digit.index_lower _)) ?_
  rw [← add_zero (S.coord _), ← S.coord_const w 1, ← coord_add]
  refine S.eval_mono (Eventually.of_forall fun i => ?_)
  simpa only [Int.cast_add, Int.cast_one, add_mul, one_mul] using (Digit.index_upper (z i)).le

end

variable (J K : α → Region) (j : α → ℤ)

lemma coordLo_le_coordHi : S.coordLo J ≤ S.coordHi J :=
  S.coord_mono (Eventually.of_forall fun i => (J i).le)

lemma coordLo_sup :
    S.coordLo (fun i => J i ⊔ K i) = min (S.coordLo J) (S.coordLo K) := S.coord_min ..

lemma coordHi_sup :
    S.coordHi (fun i => J i ⊔ K i) = max (S.coordHi J) (S.coordHi K) := S.coord_max ..

lemma coordLo_shift :
    S.coordLo (fun i => (J i).shift (j i)) = S.coordLo J + S.coord j := S.coord_add ..

lemma coordHi_shift :
    S.coordHi (fun i => (J i).shift (j i)) = S.coordHi J + S.coord j := S.coord_add ..

lemma coordLo_high :
    S.coordLo (fun i => (J i).high (j i)) = max (S.coordLo J) (min (S.coordHi J) (S.coord j)) := by
  unfold coordLo coordHi; rw [← coord_min, ← coord_max]; rfl

lemma coordHi_low :
    S.coordHi (fun i => (J i).low (j i)) = max (S.coordLo J) (min (S.coordHi J) (S.coord j)) :=
  S.coordLo_high J j

lemma coordHi_high :
    S.coordHi (fun i => (J i).high (j i)) = S.coordHi J := rfl

lemma coordLo_low :
    S.coordLo (fun i => (J i).low (j i)) = S.coordLo J := rfl

lemma coord_len :
    S.coord (fun i => (J i).len) = S.coordHi J - S.coordLo J := by
  simp_rw [Region.len_int]; exact S.coord_sub ..

variable {S J} {l u : ℝ}

lemma Box.coordLo (h : S.Box J l u) : S.coordLo J = algebraMap ℝ _ l := S.eval_tendsto_iff.mpr h.lo

lemma Box.coordHi (h : S.Box J l u) : S.coordHi J = algebraMap ℝ _ u := S.eval_tendsto_iff.mpr h.hi

lemma box_iff :
    S.Box J l u ↔ S.coordLo J = algebraMap ℝ _ l ∧ S.coordHi J = algebraMap ℝ _ u :=
  ⟨fun h => ⟨h.coordLo,h.coordHi⟩, fun h => ⟨S.eval_tendsto_iff.mp h.1,S.eval_tendsto_iff.mp h.2⟩⟩

end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence

open Schanuel.MovingFlags

namespace PeriodBounds

namespace LimitStates.Scale

export OAI.Analysis.Scale (coord coordLo coordHi coord_mono coord_lt coord_zero coord_add
  coord_neg coord_sub coord_max coord_min coord_eq coord_eq_coord coord_const coord_index
  coordLo_le_coordHi coordLo_sup coordHi_sup coordLo_shift coordHi_shift coordLo_high coordHi_low
  coordHi_high coordLo_low coord_len box_iff)

end LimitStates.Scale

open LimitStates
open scoped Alphabet

variable [Digit] {α : Type} {t : Therm}

namespace LimitStates.Batch

variable (B : Batch α) (J : α → Region)

lemma mass_word :
    B.mass (fun i => Word (J i)) = B.coordHi J - B.coordLo J := by
  rw [← B.coord_len]
  simp [mass, Scale.coord, Word, DigitRing.width_eq]

lemma mass_all (I : Type) [Finite I] :
    B.mass (fun i => Labels ((J i).all I)) = Nat.card I * (B.coordHi J - B.coordLo J) := by
  rw [← B.coord_len, ← map_natCast (algebraMap ℝ _)]
  unfold Scale.coord
  rw [← B.eval_const_mul]
  simp [mass, width_all, mul_assoc]

end LimitStates.Batch

namespace FullBand

variable {B : Batch α} {I : Type} [Finite I] {J K : α → Region}

lemma onBand_length [Arena.Facts] (a : FullBand B t I) (J) :
    (a.onBand J).length = a.gain J + algebraMap ℝ _ (Nat.card I * t.l) * (B.coordHi J - B.coordLo J) := by
  rw [gain_eq, B.mass_all, map_mul, map_natCast]
  ring

section

variable [Lens] [B.VanishingBatch]

lemma excess_nonneg (a : FullBand B t I) (L) : 0 ≤ a.excess L :=
  sub_nonneg.mpr (Obj.length_mono (a.band_restrict L).lower)

lemma excess_le (a : FullBand B t I) (L) :
    a.excess L ≤ algebraMap ℝ _ t.width * B.mass (fun i => Labels (L i)) := by
  have h := Obj.length_mono (a.band_restrict L).upper
  rw [Obj.length_anchor] at h
  rw [excess_eq, Therm.width, map_sub, sub_mul]
  exact sub_le_sub h le_rfl

lemma gain_nonneg (a : FullBand B t I) (J) : 0 ≤ a.gain J := a.excess_nonneg _

lemma gain_bound (a : FullBand B t I) (J) :
    a.gain J ≤ algebraMap ℝ _ (Nat.card I * t.width) * (B.coordHi J - B.coordLo J) := by
  refine le_trans (a.excess_le _) ?_
  rw [B.mass_all, map_mul, map_natCast]
  exact le_of_eq (by ring)

end

section

variable [DigitBand.CropLaw] [B.VanishingBatch]

section

variable [Arena.Facts] {x : FullBand B t I} {j : α → ℤ}
variable (len : ∀ L, (x.restrict L).length =
  B.eval fun i => (B.arena i).length ((L i).step (B.arena i) t (j i)))
include len

lemma excess_step (L) :
    x.excess L = algebraMap ℝ _ t.width * B.mass (fun i => Labels ((L i).high fun _ => j i)) := by
  simp only [excess_eq, len, DigitBand.length_step, Scale.eval_add, Scale.eval_const_mul, Batch.mass]
  abel

lemma gain_step (J) :
    x.gain J = algebraMap ℝ _ (Nat.card I * t.width) *
      (B.coordHi J - max (B.coordLo J) (min (B.coordHi J) (B.coord j))) := by
  rw [gain, excess_step len]
  change _ * B.mass (fun i => Labels (((J i).high (j i)).all I)) = _
  rw [B.mass_all, B.coordHi_high, B.coordLo_high, map_mul, map_natCast]
  ring

end

variable [BandStepComparison] {x : FullBand B t I} {j : α → ℤ}

lemma StepAt.excess (h : x.StepAt j) (L) :
    x.excess L = algebraMap ℝ _ t.width * B.mass (fun i => Labels ((L i).high fun _ => j i)) :=
  excess_step h.restrict_length L

lemma StepAt.gain (h : x.StepAt j) (J) :
    x.gain J = algebraMap ℝ _ (Nat.card I * t.width) *
      (B.coordHi J - max (B.coordLo J) (min (B.coordHi J) (B.coord j))) :=
  gain_step h.restrict_length J

end

namespace StepAt

variable [BandStepComparison] [B.VanishingBatch] {j k : α → ℤ}

lemma length_coord {x : FullBand B t I} (h : x.StepAt j) :
    x.length = -(algebraMap ℝ _ (Nat.card I * t.width) * B.coord j) := h.length_eq

lemma congr_coord {x : FullBand B t I} (h : x.StepAt j) (e : B.coord j = B.coord k) : x.StepAt k :=
  h.congr e

lemma le_coord {x y : FullBand B t I} (h : x.StepAt j) (g : y.StepAt k) (e : B.coord k ≤ B.coord j) :
    x ≤ y := by
  rcases e.eq_or_lt with e | e
  · exact (h.uniq (g.congr_coord e)).le
  · exact h.le g ((B.coord_lt e).mono fun _ s => s.le)

variable [StateSpace.TensorFacts] {P : Type} [Finite P]

lemma tensor {x : FullBand B t I} {y : FullBand B t P} (h : x.StepAt j) (g : y.StepAt j) :
    (x.tensor y).StepAt j := by
  obtain ⟨r, a, s, u⟩ := h
  obtain ⟨q, b, t, v⟩ := g
  refine ⟨_, a+b, s.tensor t, ?_⟩
  filter_upwards [u,v] with i l m
  exact ⟨l.low.tensor m.low, l.high.tensor m.high⟩

lemma reindex {x : FullBand B t I} (h : x.StepAt j) (e : I ≃ P) :
    (x.reindex e).StepAt j := by
  obtain ⟨r, a, s, u⟩ := h
  exact ⟨_, a, s.reindex e, u.mono fun _ l => ⟨l.low.reindex e, l.high.reindex e⟩⟩

lemma pile {x : P → FullBand B t I} (h : ∀ p, (x p).StepAt j) : (FullBand.pile x).StepAt j := by
  obtain ⟨y, s, _⟩ := exists_stepAt (B := B) (t := t) (I := I) j
  rw [funext (fun p => (h p).uniq s)]
  obtain ⟨r, a, sr, u⟩ := s
  exact ⟨_, a.fan P, BandFamily.Shows.pile fun _ => sr, u.mono fun _ l =>
    ⟨StateSpace.tails_pile fun _ => l.low, StateSpace.tails_pile fun _ => l.high⟩⟩

lemma ctensor {x : ComplexBand B t I} {y : ComplexBand B t P} (h : x.StepAt j) (g : y.StepAt j) :
    (x.ctensor y).StepAt j := by
  rw [ctensor_eq]; exact (h.tensor g).reindex _

lemma creindex {x : ComplexBand B t I} (h : x.StepAt j) (e : I ≃ P) : (x.creindex e).StepAt j :=
  h.reindex _

lemma cpile {x : P → ComplexBand B t I} (h : ∀ p, (x p).StepAt j) : (FullBand.cpile x).StepAt j := by
  rw [cpile_eq]; exact (pile h).reindex _

lemma family {x : I → FullBand B t Unit} (h : ∀ p, (x p).StepAt j) : (FullBand.family x).StepAt j := by
  rw [family_eq]; exact (pile h).reindex _

lemma cfamily {x : I → ComplexBand B t Unit} (h : ∀ p, (x p).StepAt j) : (FullBand.cfamily x).StepAt j := by
  rw [cfamily_eq]; exact (cpile h).creindex _

lemma toComplex {x : FullBand B t I} (h : x.StepAt j) : x.toComplex.StepAt j := by
  rw [toComplex_eq]; exact (pile fun _ => h).reindex _

lemma maxwell [StateSpace.MaxwellFacts] {x : ComplexBand B t I} (h : x.StepAt j) : x.Maxwell := by
  obtain ⟨y, s, m⟩ := exists_stepAt (B := B) (t := t) (I := I) j
  rw [h.uniq s.toComplex]; exact m.toComplex

end StepAt

end FullBand

end PeriodBounds

end OAI.NumberTheory.Transcendence
