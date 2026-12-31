module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Punch

/-!
# Sound volume bounds and settings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


def Ceiling (V : Album) (F : Face) (L M : ℝ) :=
  1 ≤ M ∧ ∀ s ∈ F.slots, ∀ y, 0 ≤ y → (∀ c, y c ≤ L) → |V.vol V.center s y| ≤ M - 1

lemma ceiling (V : Album) (F : Face) (L : ℝ) : ∃ M, Ceiling V F L M := by
  obtain ⟨k,g⟩ := Classical.axiomOfChoice
    (fun s => bounded_width isCompact_univ (V.continuous s) L)
  refine ⟨(∑ s ∈ F.slots, k s) + 1,
    le_add_of_nonneg_left (sum_nonneg fun s _ => (g s).1.le), ?_⟩
  intro s m y p l
  rw [add_sub_cancel_right]
  exact ((g s).2 _ trivial _ p l).trans (single_le_sum (fun s _ => (g s).1.le) m)

lemma plan (j : Job) (F : Face) {M : ℝ} (h : 1 ≤ M) :
    ∃ p : Budget, p.M = M ∧ p.e ≤ 1 ∧ p.e ≤ j.e ∧ p.gap F.slots.card ≤ j.e := by
  let f := (F.slots.card : ℝ) * M^F.slots.card
  have : 0 < M := lt_of_lt_of_le one_pos h
  have u : 0 ≤ f := by unfold f; positivity
  let x := min 1 j.e
  have z : 0 < x := lt_min one_pos j.epos

  have k : x/(f+1) ≤ x := div_le_self z.le (by linarith)
  refine ⟨⟨M,h,x/(f+1),by positivity⟩,rfl,k.trans (min_le_left ..),k.trans (min_le_right ..),
    le_trans ?_ (show x ≤ j.e from min_le_right ..)⟩
  change f * (x/(f+1)) ≤ x
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

lemma center_close (V : Album) (s : ℕ) (L : ℝ) {e : ℝ} (h : 0 < e) :
    ∀ᶠ θ in 𝓝 V.center, ∀ y, 0 ≤ y → (∀ c, y c ≤ L) →
      |V.vol θ s y - V.vol V.center s y| ≤ e := by
  have q : Continuous (fun x : V.Θ × (Col → ℝ) =>
      |V.vol x.1 s x.2 - V.vol V.center s x.2|) :=
    ((V.continuous s).sub
      ((V.continuous s).comp (continuous_const.prodMk continuous_snd))).abs
  have k : IsCompact (Set.Icc 0 (fun _ : Col => L)) := isCompact_Icc
  obtain ⟨U,W,u,-,c,k,g⟩ := generalized_tube_lemma (isCompact_singleton (x:=V.center)) k
    ((isOpen_Iio (a:=e)).preimage q)
    (by rintro ⟨_,y⟩ ⟨rfl,_⟩; simpa using h)
  filter_upwards [u.mem_nhds (c (Set.mem_singleton _))] with θ m y n b
  have z : |V.vol θ s y - V.vol V.center s y| < e :=
    g (show (θ,y) ∈ _ from ⟨m,k ⟨n,b⟩⟩)
  exact z.le

variable {I : Type} {U : UFrame I} {D : Deck U}

def Forecast (V : Album) (F : Face) (T : Tray) (L : ℝ) (θ : V.Θ) (p : Budget) :=
  ∀ ⦃s t X⦄, Balloon T F s t L X →
    |V.vol θ s (width X.pay) - V.vol V.center s X.widthR| ≤ p.e/3 ∧
    |V.vol V.center s X.widthR| ≤ p.M-p.e

lemma forecast (v : D.Valid) {V : Album} {F : Face} {L : ℝ} {θ : I → V.Θ}
    (k : Tendsto θ U.f (𝓝 V.center)) (p : Budget)
    (h : Ceiling V F L p.M) (small : p.e ≤ 1) :
    ∀ᶠ i in U.f, Forecast V F (D.tray i) L (θ i) p := by
  have pos : 0 < p.e/6 := by have := p.positive; positivity
  have q : ∀ᶠ i in U.f, ∀ s ∈ F.slots, ∀ t X, Balloon (D.tray i) F s t L X →
      |V.vol (θ i) s (width X.pay) - V.vol V.center s X.widthR| ≤ p.e/3 ∧
      |V.vol V.center s X.widthR| ≤ p.M-p.e := by
    refine (eventually_all_finset _).mpr fun s m => ?_
    obtain ⟨δ,d,w⟩ := width_modulus isCompact_univ (V.continuous s) L pos
    filter_upwards [v.slack.eventually (gt_mem_nhds d), k.eventually (center_close V s L pos)]
      with i slim g t X a
    have slim' : (X.slack : ℝ) ≤ δ :=
      le_trans (Rat.cast_le.mpr (Tokens.slack_mono a.valid)) slim.le
    have b : X.widthR ≤ width X.pay := fun c => Rat.cast_le.mpr (a.plain.lower c)

    have n : 0 ≤ X.widthR := fun c => Rat.cast_nonneg.mpr (a.plain.nonneg c)
    have l : ∀ c, X.widthR c ≤ L := fun c => (b c).trans (a.bound c)
    refine ⟨?_, (h.2 _ m _ n l).trans (by linarith)⟩
    have e (c) : (width X.pay - X.widthR) c ≤ δ := by
      rw [Pi.sub_apply,sub_le_iff_le_add']
      refine le_trans ?_ (add_le_add le_rfl slim')
      unfold width Tokens.widthR; exact_mod_cast a.plain.upper c
    have x := w (θ i) trivial _ _ n l (sub_nonneg.mpr b) e
    rw [add_sub_cancel] at x
    exact (abs_sub_le _ _ _).trans ((add_le_add x (g _ n l)).trans (by linarith))
  exact q.mono fun _ f _ _ _ a => f _ a.active _ _ a


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
