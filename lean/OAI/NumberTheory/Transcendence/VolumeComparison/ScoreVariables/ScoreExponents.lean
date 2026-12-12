module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Rename
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Sector

/-!
# Extra variables for the scores

Compare many earlier arguments with sectors, tags, etc.,
in particular PadicSchanuel.Sampling and PeriodRelations Judge.
Here producing the histogram sectors of **series coefficients**
simply as coefficients, by adding extra variables.

* `board`: the formal tensor.
* `play`: its relation to a scored reading.
* `entry`: in a power. Already, multiindices distinguish sectors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds Puiseux

open scoped Classical

abbrev Pins (J C : Type) := J ⊕ Option C

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
    (T : Test M Y Q C J K)

local notation "P" => Pins J C

abbrev old : J ↪ P := .inl

def needle (n : ℤ) (ν : C → ℤ) : P → ℤ :=
  Sum.elim 0 (fun c => c.elim (-n) ν)

def mark (c : C) : P → ℤ := needle 1 (Pi.single c 1)

def withTag (c : C) (g : Puiseux J K) : Puiseux P K :=
  HahnSeries.single (mark c) 1 * rename old g

theorem eval_tag [Fintype J] [Fintype C] {W : Type} [NormedField W]
    (σ : K →+* W) (z : P → W) (c : C) (g : Puiseux J K)
    (hz : ∀ a, z (.inr a) ≠ 0) :
    eval σ z (withTag c g) =
      (z (.inr (some c)) / z (.inr none)) * eval σ (z ∘ old) g := by
  rw [← eval_rename old]
  unfold eval
  rw [← (Equiv.addRight (mark c)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [show (Equiv.addRight (mark c)) a = a + mark c from rfl, term, term, withTag,
    HahnSeries.coeff_single_mul,
    add_sub_cancel_right, one_mul, mul_left_comm (z _ / z _)]
  congr 1
  simp only [mon, Fintype.prod_sum_type, Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]
  simp [mark, needle, Fintype.prod_option, Pi.single_apply, div_eq_mul_inv]
  ac_rfl

variable [Fintype C] [Nonempty C]

def cloth (q : Q) (c : C) := (T.block q c).map (withTag c)
def board (i : K →+* F) := (stitch M Y (cloth T)).map (up i)

section
variable {f : ValuationType}

def tags (f : ValuationType) (z : Option C → f.Top) : C → ℂ :=
  fun c => f.down (z (some c) / z none)

def orig (i : K →+* F) (p : Port P F f) : Port J K f :=
  ⟨p.σ.comp i, p.z ∘ Sum.inl⟩

theorem play [Fintype J] (i : K →+* F) (p : Port P F f)
    (hz : ∀ a, p.z (.inr a) ≠ 0) :
    p.evalM (board T i) = T.run (orig i p) (tags f (p.z ∘ Sum.inr)) := by
  ext x ⟨g,y⟩
  rw [Port.evalM_apply, board, Matrix.map_apply, eval_up, Test.run]
  by_cases h : ∃ c, g = fun _ => c
  · obtain ⟨c,rfl⟩ := h
    rw [stitch_sync _ _ _ T.nonempty, cloth, Matrix.map_apply, eval_tag _ _ _ _ hz, map_mul,
      stitch_sync _ _ _ T.nonempty]
    rfl
  · push Not at h
    rw [stitch_off _ _ _ _ _ h, stitch_off _ _ _ _ _ h, eval_zero, map_zero]

end

variable {l : ℕ}

theorem mark_sum (x : Fin l → T.Labels) :
    ∑ k, mark (J := J) (T.label (x k)) = needle l (T.counts x) := by
  funext j
  rcases j with j|(_|c) <;> simp [needle, mark, Test.counts, Finset.sum_apply]

theorem board_entry (i : K →+* F) (x : T.Labels) :
    board T i x.1 x.2 = up i (withTag (T.label x) (T.unscored x)) := by
  rw [board, Matrix.map_apply, Test.unscored]
  rcases x with ⟨a,g,b⟩
  dsimp only [Function.uncurry]
  by_cases h : ∃ c, g = fun _ => c
  · obtain ⟨c,rfl⟩ := h
    rw [stitch_sync _ _ _ T.nonempty, stitch_sync _ _ _ T.nonempty]
    rfl
  · push Not at h
    rw [stitch_off _ _ _ _ _ h, stitch_off _ _ _ _ _ h, withTag, map_zero (rename old), mul_zero]

theorem board_prod (i : K →+* F) (x : Fin l → T.Labels) :
    ∏ k, board T i (x k).1 (x k).2 =
      up i (HahnSeries.single (needle l (T.counts x)) 1 * rename old (tpow T.unscored l x)) := by
  simp_rw [board_entry T i, ← map_prod, withTag, Finset.prod_mul_distrib, ← map_prod, ← mark_sum]
  congr 2
  generalize (Finset.univ : Finset (Fin l)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, ih, HahnSeries.single_mul_single, mul_one, Finset.sum_insert hk]

omit [Fintype C] [Nonempty C] in
theorem pad_right {A : Type} [AddMonoid A] (a : J → A) (c : Option C) :
    pad old a (.inr c) = 0 := by
  refine pad_off _ _ ?_
  rintro ⟨j,eq⟩
  cases eq

def ix (l : ℕ) (a : J → ℤ) (ν : C → ℤ) : P → ℤ :=
  pad old a + needle l ν

theorem entry (i : K →+* F) (x : Fin l → T.Labels) (a : J → ℤ) (ν : C → ℤ) :
    (∏ k, board T i (x k).1 (x k).2).coeff (ix l a ν) = i (T.sector l a ν x) := by
  rw [board_prod, coeff_up, HahnSeries.coeff_single_mul, ix, one_mul, Test.sector]
  split
  · subst ν
    rw [add_sub_cancel_right, coeff_rename]
  · rename_i h
    rw [coeff_rename_off]
    rintro ⟨b,eq⟩
    apply h
    funext c
    apply_fun (· + needle l (T.counts x)) at eq
    rw [sub_add_cancel] at eq
    simpa [pad_right, needle] using congrFun eq (.inr (some c))

theorem entry_tagged (i : K →+* F) (x : Fin l → T.Labels) (r : P → ℤ)
    (hn : (∏ k, board T i (x k).1 (x k).2).coeff r ≠ 0) :
    ∃ a ν, r = ix l a ν := by
  rw [board_prod, coeff_up, HahnSeries.coeff_single_mul, one_mul, Ne, map_eq_zero] at hn
  obtain ⟨a,_,e⟩ := (support_rename ..).subset hn
  exact ⟨a,_,(eq_sub_iff_add_eq.mp e).symm⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables
