module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc

/-!
# Continuous representatives from local estimates
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

open scoped unitInterval Topology

variable {K : Type*} [PseudoMetricSpace K] [CompactSpace K]

/-- Continuous selection by gluing. Compare `CAT.LoopApprox` for a density
lemma; we similarly use patching here, phrased as a convex constraint
varying over the compact space. -/
theorem mix_select
    {W : Type*} [TopologicalSpace W] (mix : W → W → I → W)
    (mix_zero : ∀ a b, mix a b 0 = a) (mix_one : ∀ a b, mix a b 1 = b)
    (mix_cont : Continuous (fun p : W × W × I => mix p.1 p.2.1 p.2.2))
    (S : K → W → Prop)
    (convex : ∀ z a b, S z a → S z b → ∀ t, S z (mix a b t))
    (h : ∀ z, ∃ g : K → W, Continuous g ∧ ∀ᶠ y in 𝓝 z, S y (g y)) :
    ∃ g : K → W, Continuous g ∧ ∀ z, S z (g z) := by
  classical
  choose g hg he using h
  choose r hr hs using (fun z => Metric.eventually_nhds_iff.mp (he z))
  cases isEmpty_or_nonempty K
  · exact ⟨isEmptyElim, continuous_of_discreteTopology, isEmptyElim⟩
  let U (z : K) := ball z (r z / 2)
  have aux (s : Finset K) :
      ∃ f : K → W, Continuous f ∧ ∀ w ∈ s, ∀ y ∈ U w, S y (f y) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_, hg (Classical.arbitrary K), by simp⟩
    | @insert z s _ ih =>
      obtain ⟨f, hf, hs'⟩ := ih
      let t (y : K) := Set.projIcc 0 1 zero_le_one ((r z - dist y z)/(r z/2))
      have ht : Continuous t := by unfold t; fun_prop
      refine ⟨fun y => mix (f y) (g z y) (t y),
        mix_cont.comp (hf.prodMk ((hg z).prodMk ht)), ?_⟩
      intro w hw y hy
      dsimp only
      rcases Finset.mem_insert.mp hw with he|hw
      · subst w
        change dist y z < r z / 2 at hy
        have ht1 : t y = 1 := Set.projIcc_of_right_le zero_le_one
          ((le_div_iff₀ (half_pos (hr z))).mpr (by linarith))
        rw [ht1, mix_one]
        exact hs z (hy.trans (half_lt_self (hr z)))
      specialize hs' w hw y hy
      by_cases hn : dist y z < r z
      · exact convex y _ _ hs' (hs z hn) _
      · have ht0 : t y = 0 := Set.projIcc_of_le_left zero_le_one
          ((div_le_iff₀ (half_pos (hr z))).mpr (by linarith))
        rw [ht0, mix_zero]
        exact hs'
  obtain ⟨s, hc⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, mem_ball_self (half_pos (hr z))⟩)
  obtain ⟨f, hf, hs'⟩ := aux s
  refine ⟨f, hf, fun z => ?_⟩
  obtain ⟨w, hw, hz⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ z))
  exact hs' w hw z hz

variable {ι : Type*}

variable [StateSpace.Facts]

private def fee {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :=
  StateSpace.D x y + StateSpace.D y x

private theorem fee_choice {A : StateSpace} {X : Type} [AddCommGroup X] (x y z : A X) (t : I) :
    fee (chord x y t) z ≤ fee x z ∨ fee (chord x y t) z ≤ fee y z := by
  have h : fee (chord x y t) z ≤ (1 - t : ℝ) * fee x z + t * fee y z := by
    have h₁ := StateSpace.defect_chord id x y z z t
    have h₂ := StateSpace.defect_chord id z z x y t
    rw [chord_same] at h₁ h₂
    unfold fee StateSpace.D
    linarith
  rcases le_total (fee x z) (fee y z) with hle|hle
  · right
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (unitInterval.le_one t))]
  · left
    linarith [mul_le_mul_of_nonneg_left hle (unitInterval.nonneg t)]

variable {B : ScaledFamily ι} {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

private theorem represents_fee {a : LimitState B X} {x y z : StateFamily B X}
    (hx : x.Represents a) (hz : z.Represents a)
    (hy : y.Bounded)
    (he : ∀ i, fee (y i) (z i) ≤ fee (x i) (z i)) :
    y.Represents a := by
  have h : y.D z + z.D y ≤ x.D z + z.D x := by
    unfold StateFamily.D StateFamily.defect
    rw [← Scale.eval_add, ← Scale.eval_add]
    exact B.eval_mono (.of_forall he)
  rw [(hx.equivalent hz).le, (hx.equivalent hz).ge] at h
  refine hz.of_equivalent hy ⟨?_, ?_⟩ <;> linarith [y.D_nonneg z, z.D_nonneg y]

/-- Flexible patching criterion on a compact pseudometric space.

The candidate witnesses need only be valid locally on each radius patch.
They need to be continuous as a function of `z`, not of the patch index `w`. -/
theorem HasContinuousRep.of_patch {x : (ι → K) → LimitState B X}
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (p : ∀ i, K → K → B.arena i (X i))
    (hp : ∀ i w, Continuous (p i w))
    (hc : ∀ i w z, StateSpace.Caps 0 1 (p i w z))
    (hs : ∀ w z : ι → K, (∀ i, dist (z i) (w i) < δ i) →
      StateFamily.Represents (fun i => p i (w i) (z i)) (x z)) :
    HasContinuousRep x := by
  let S (i) (z : K) (y : B.arena i (X i)) :=
    StateSpace.Caps 0 1 y ∧
    ∃ w, dist z w < δ i ∧ fee y (p i z z) ≤ fee (p i w z) (p i z z)
  have h (i) : ∃ g : K → B.arena i (X i), Continuous g ∧ ∀ z, S i z (g z) := by
    apply mix_select chord chord_zero chord_one (by fun_prop)
    · rintro z a b ⟨ha, wa, dwa, ea⟩ ⟨hb, wb, dwb, eb⟩ t
      refine ⟨ha.chord hb t, ?_⟩
      rcases fee_choice a b (p i z z) t with h|h
      · exact ⟨wa, dwa, h.trans ea⟩
      · exact ⟨wb, dwb, h.trans eb⟩
    · exact fun w => ⟨_, hp i w, Metric.eventually_nhds_iff.mpr
        ⟨δ i, hδ i, fun {z} hz => ⟨hc i w z, w, hz, le_rfl⟩⟩⟩
  choose g hg s using h
  refine ⟨g, hg, fun i z => (s i z).1, fun z => ?_⟩
  choose w hw e using (fun i => (s i (z i)).2)
  exact represents_fee (hs w z hw) (hs z z (fun i => by simpa using hδ i))
    ⟨_, _, .of_forall fun i => (s i (z i)).1⟩ e

theorem HasContinuousRep.of_coarse {x : (ι → K) → LimitState B X}
    (p : ∀ i, K → B.arena i (X i))
    (hc : ∀ i z, StateSpace.Caps 0 1 (p i z))
    (hs : ∀ z, StateFamily.Represents (fun i => p i (z i)) (x z))
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (he : ∀ z w, (∀ i, dist (z i) (w i) < δ i) → x z = x w) :
    HasContinuousRep x :=
  .of_patch hδ (fun i w _ => p i w) (fun _ _ => continuous_const)
    (fun i w _ => hc i w)
    (fun w z h => by rw [he z w h]; exact hs w)

omit [StateSpace.Facts] in
theorem _root_.OAI.Analysis.Scale.coarse_le {s : Scale ι} (hw : Tendsto s.weight s.U (𝓝 0))
    {f : ι → K × K → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ ∀ z w : ι → K,
      (∀ᶠ i in s.U, dist (z i) (w i) < δ i) →
      s.eval (fun i => f i (z i, w i)) ≤ s.eval (fun i => f i (w i, w i)) := by
  choose δ hδ h using (fun i => Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hf i)) 1 one_pos)
  have e : s.eval (fun _ => 1) = 0 := s.eval_eq_zero_iff.mpr (by simpa using hw)
  refine ⟨δ,hδ, fun z w hn => ?_⟩
  refine le_trans ?_ ((add_le_add (le_refl _) e.le).trans_eq (add_zero _))
  rw [← s.eval_add]
  refine s.eval_mono (hn.mono fun i hi => ?_)
  have t : dist (f i (z i, w i)) (f i (w i, w i)) < 1 :=
    h i (by simp [Prod.dist_eq, hi])
  rw [Real.dist_eq] at t
  exact sub_le_iff_le_add'.mp (abs_lt.mp t).2.le

/-- The converse: hasContinuousRep implies local constancy, for infinitesimal weights. -/
theorem HasContinuousRep.coarse {x : (ι → K) → LimitState B X} (hx : HasContinuousRep x)
    (hw : Tendsto B.weight B.U (𝓝 0)) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ ∀ z w : ι → K,
      (∀ᶠ i in B.U, dist (z i) (w i) < δ i) → x z = x w := by
  obtain ⟨p,hp,_,hs⟩ := hx
  let f (i) (a : K × K) := StateSpace.defect id (p i a.2) (p i a.1)
  have hc (i) : Continuous (f i) := by
    have h : Continuous (fun a : K × K => (p i a.2, p i a.1)) :=
      ((hp i).comp continuous_snd).prodMk ((hp i).comp continuous_fst)
    -- Infer composed function type without an expected type, for performance.
    have H := (StateSpace.continuous_defect id).comp h
    exact H
  obtain ⟨δ,hδ,h⟩ := Scale.coarse_le hw hc
  have he (z w : ι → K) (hn : ∀ᶠ i in B.U, dist (z i) (w i) < δ i) : x z ≤ x w := by
    refine LimitState.le_def.mpr (le_antisymm ?_ (LimitState.D_nonneg ..))
    refine le_trans ((hs z).D_eq (hs w)).ge (le_trans ?_
      (((hs w).D_eq (hs w)).le.trans_eq (LimitState.D_self _)))
    exact h z w hn
  exact ⟨δ,hδ, fun z w hn => (he z w hn).antisymm (he w z
    (hn.mono fun i hi => (dist_comm ..).trans_lt hi))⟩
