module

public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import OAI.NumberTheory.HeckeWeil.AR.Fold

/-!
# Exact midpoint by folding simple flags

For any finite collection of pairs of simple flags there is a
common list of folds (opposite scalar shifts followed by sorting)
that collapses every pair to two copies of its midpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}


theorem Simple.finite_score (hx : Simple x)
    {D : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw D μ c) (xm : x ∈ D) :
    ∃ S : Finset ℝ, ∀ᵐ ω ∂μ, ω x ∈ S := by
  -- Recover the score from which of the finitely many cuts we see.
  let read (A : Set (Obj X)) :=
    sSup ((fun q : ℚ => (q : ℝ)) '' {q | cut x q ∈ A})
  have ae : ∀ᵐ ω ∂μ, ∀ q : ℚ, ω ∈ seen (cut x q) ↔ q ≤ ω x :=
    ae_all_iff.mpr fun q => (h.seen_cut xm q).mono fun _ => Iff.of_eq
  refine ⟨(hx.finite.powerset.image read).toFinset, ?_⟩
  filter_upwards [ae] with ω hω
  rw [Finite.mem_toFinset]
  refine ⟨range (cut x) ∩ {U | ω ∈ seen U}, inter_subset_left, ?_⟩
  have hq (q : ℚ) :
      cut x q ∈ range (cut x) ∩ {U | ω ∈ seen U} ↔ q ≤ ω x :=
    (and_iff_right (mem_range_self _)).trans (hω q)
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨q,h',rfl⟩
      exact (hq q).mp h'
    · intro b hb
      by_contra! he
      obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn he
      exact h₁.not_ge (hb ⟨q,(hq q).mpr h₂.le,rfl⟩)
  · obtain ⟨q,h'⟩ := exists_rat_lt (ω x)
    exact ⟨_,q,(hq q).mpr h'.le,rfl⟩

theorem Simple.finite_displ [ScoreTheory X] (hx : Simple x) :
    ∃ S : Finset ℝ, ∀ᵐ a ∂displ 0 x, a ∈ S := by
  obtain ⟨D,hD,xm,-⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,h⟩ := hD.scores
  obtain ⟨S,hS⟩ := hx.finite_score h xm
  have e : μ.map (fun ω => ω x) = displ 0 x := by simpa using h.map_eval xm
  refine ⟨S, ?_⟩
  rw [← e]
  exact (ae_map_iff (measurable_pi_apply x).aemeasurable S.measurableSet).mpr hS

theorem Simple.of_finite_displ [CutTheory X] {S : Set ℝ} (hs : S.Finite)
    (h : ∀ᵐ a ∂displ 0 x, a ∈ S) : Simple x := by
  apply Set.Finite.of_finite_image (f := len)
  · refine (hs.powerset.image (displ 0 x).real).subset ?_
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    rw [← tail_displ]
    refine ⟨S ∩ Ici t, inter_subset_left, measureReal_congr ?_⟩
    filter_upwards [h] with a ha
    exact propext (and_iff_right ha)
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ he
    by_contra ne
    rcases le_total s t with hst|hts
    · exact (strictMono_len ((antitone_cut x hst).lt_of_ne (Ne.symm ne))).ne he.symm
    · exact (strictMono_len ((antitone_cut x hts).lt_of_ne ne)).ne he

namespace Coalesce
open Fold

/-- Effect of a schedule of folds on a single displacement value. -/
def effect : List ℝ → ℝ → ℝ
  | [], d => d
  | r :: l, d => |effect l d - 2 * r|

theorem effect_append_singleton (l : List ℝ) (d r : ℝ) :
    effect (l ++ [r]) d = effect l |d - 2 * r| := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, effect, ih]; rfl

theorem exists_schedule (S : Finset ℝ) :
    ∃ l, ∀ d ∈ S, effect l d = 0 := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
    · obtain ⟨a,ha,b,hb,ne⟩ := h
      let r := (a+b)/4
      let f := fun d => |d - 2*r|
      have eq : f a = f b := by
        dsimp [f,r]
        rw [abs_eq_abs]
        right; ring
      have lt : (S.image f).card < S.card :=
        Finset.card_image_le.lt_of_ne (fun e => ne (Finset.card_image_iff.mp e ha hb eq))
      obtain ⟨l, hl⟩ := ih _ (by omega : (S.image f).card < _) _ rfl
      exact ⟨l ++ [r], fun d hd =>
        (effect_append_singleton ..).trans (hl _ (Finset.mem_image_of_mem f hd))⟩
    · push Not at h
      rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
      · exact ⟨[], by simp [e]⟩
      · refine ⟨[a/2], fun b hb => ?_⟩
        rw [h b hb a ha, effect, effect, abs_eq_zero]; ring


theorem run_effect {D : Set X} {μ : Measure (X → ℝ)} (hD : MaxFlat D)
    (h : ScoreLaw D μ) (xm : x ∈ D) (ym : y ∈ D) (l : List ℝ) :
    (run l (x,y)).1 ∈ D ∧ (run l (x,y)).2 ∈ D ∧
    (∀ᵐ ω ∂μ, ω (run l (x,y)).2 - ω (run l (x,y)).1 = effect l (ω y - ω x)) := by
  induction l with
  | nil => exact ⟨xm,ym,.of_forall fun _ => rfl⟩
  | cons r l ih =>
    obtain ⟨a,b,e⟩ := ih
    have u := hD.shift_mem a r
    have v := hD.shift_mem b (-r)
    refine ⟨hD.inf_mem u v, hD.sup_mem u v, ?_⟩
    simp only [run, step, effect]
    filter_upwards [h.ae_sup u v, h.ae_inf u v,
      h.ae_shift a r, h.ae_shift b (-r), e] with ω h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, max_sub_min_eq_abs, ← h5]
    congr 1; ring

theorem eq_of_score_ae {D : Set X} {μ : Measure (X → ℝ)}
    (h : ScoreLaw D μ) (xm : x ∈ D) (ym : y ∈ D)
    (e : ∀ᵐ ω ∂μ, ω x = ω y) : x = y := by
  have same (z : X) (zm : z ∈ D) : pair x z = pair y z := by
    have i : (∫ ω, ω x * ω z ∂μ) = ∫ ω, ω y * ω z ∂μ :=
      integral_congr_ae (e.mono fun _ e => congrArg (· * _) e)
    rwa [h.integral_mul xm zm, h.integral_mul ym zm, one_mul, one_mul] at i
  apply dist_eq_zero.mp
  rw [← sq_eq_zero_iff, dist_sq_eq, ← pair_self, ← pair_self,
    same _ xm, OAI.NumberTheory.HeckeWeil.AR.pair_comm y x, ← same _ ym]
  ring

theorem exists_spectrum [ScoreTheory X] (hx : Simple x) (hy : Simple y) :
    ∃ S : Finset ℝ, ∀ l, (∀ d ∈ S, effect l d = 0) →
      run l (x,y) = (halfChord x y, halfChord x y) := by
  obtain ⟨D,hD,xm,ym⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,h⟩ := hD.scores
  obtain ⟨S,hS⟩ := hx.finite_score h xm
  obtain ⟨T,hT⟩ := hy.finite_score h ym
  refine ⟨Finset.image₂ (· - ·) T S, fun l hl => ?_⟩
  obtain ⟨a,b,e⟩ := run_effect hD h xm ym l
  have pab := eq_of_score_ae h b a (by
    filter_upwards [e,hS,hT] with ω e' xs ys
    rw [← sub_eq_zero, e']
    exact hl _ (Finset.mem_image₂_of_mem ys xs))
  have m := Fold.mid l (x,y)
  rw [pab] at m
  have m' : _ = halfChord x y := m
  have m'' : (run l (x,y)).1 = halfChord x y := by simpa [halfChord] using m'
  exact Prod.ext m'' (pab.trans m'')

/-- One list of folds carries each of finitely many pairs exactly to its midpoint. -/
theorem exists_run [ScoreTheory X] {ι : Type*} [Finite ι] {a b : ι → X}
    (ha : ∀ i, Simple (a i)) (hb : ∀ i, Simple (b i)) :
    ∃ l, ∀ i, run l (a i, b i) = (halfChord (a i) (b i), halfChord (a i) (b i)) := by
  classical
  let := Fintype.ofFinite ι
  choose S hS using fun i => exists_spectrum (ha i) (hb i)
  obtain ⟨l,hl⟩ := exists_schedule (Finset.univ.biUnion S)
  exact ⟨l, fun i => hS i _ fun d hd =>
    hl d (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hd⟩)⟩

theorem exists_run_one [ScoreTheory X] (hx : Simple x) (hy : Simple y) :
    ∃ l, run l (x,y) = (halfChord x y, halfChord x y) :=
  (exists_run (fun _ : Unit => hx) (fun _ => hy)).imp fun _ h => h ()

end Coalesce

end OAI.NumberTheory.ShaFiniteness
