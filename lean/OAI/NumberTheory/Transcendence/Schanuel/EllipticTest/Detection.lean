module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Criterion
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Detection

Further properties of steady states for the EllipticTest argument.

* Pass is closed under W disk interpolation.
* Steady states are invariant under any rotation fixing all base states
  (via a displacement probe).
* A criterion for vanishing spin of steady states, given a supply of spin probes.

In the last bullet the hypothesis goes across all strands, as we will apply on a padded
strand where the state has Pass with a specified tolerance. The resulting spin information
descends to the original strand.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Growth Return Circuit Filter Metric
open scoped Alphabet

namespace EllipticReturn.Probe

variable {A : StateSpace} {X G : Type} [Group G] {Δ : A X → ℝ}

lemma rim {ρ : G →* Equiv.Perm X} (h : Probe ρ Δ)
    {f : ℂ → A X} (hf : WHolo f (closedBall 0 1)) :
    ∃ w : Circle, ∀ z ∈ closedBall (0 : ℂ) 1, Δ (f z) ≤ Δ (f w) := by
  let u : C(Circle, A X) := ⟨_, hf.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)⟩
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (h.continuous.comp u.continuous).continuousOn
  refine ⟨w, fun z hz => ?_⟩
  rw [hf.eq_fill u (fun _ => rfl) hz]
  rcases disk_cases hz with hj|⟨v,rfl⟩
  · rw [fill_eq hj]
    exact h.w_le _ _ (fun _ => hw (Set.mem_univ _))
  · rw [fill_circle]
    exact hw (Set.mem_univ v)

lemma movement (ρ : G →* Equiv.Perm X) (g : G) :
    Probe ρ (fun x : A X => dist (run (ρ g) x) x) where
  nonneg _ := dist_nonneg
  lip x y := by
    rw [← Real.dist_eq]
    refine (dist_dist_dist_le ..).trans ?_
    rw [dist_run]
    linarith [dist_nonneg (x := x) (y := y)]
  invariant e he x := by
    have hc : (e ⨟ ρ g : X ⇝ X) = ρ g ⨟ e := (he g).eq.symm
    rw [← run_seq, hc, run_seq, dist_run]
  chord_le x y t := by
    rw [run_chord]
    refine (dist_chord_le ..).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ (dist (run (ρ g) y) y)) (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left (le_max_right (dist (run (ρ g) x) x) _) t.2.1)).trans ?_)
    rw [← add_mul, sub_add_cancel, one_mul]
  w_le u b hu := by
    have hb : 0 ≤ b := dist_nonneg.trans (hu 1)
    have hm : WMap (fun x : A X => run (ρ g) x) := PreservesInterpolation.wMap_run _
    let v : C(Circle, A X) := ⟨_, hm.continuous.comp u.continuous⟩
    rw [hm.map u v (fun _ => rfl)]
    refine (lipschitz_wCenter.dist_le_mul v u).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact (ContinuousMap.dist_le hb).mpr hu

end EllipticReturn.Probe

namespace EllipticTest

open EllipticReturn Strand

variable {ι : Type} {B : ScaledFamily ι} {S : Strand B} {P : BaseFam B} {x : S.At}

lemma Pass.rim {ε : ℝ} (f : ∀ i, ℂ → B.arena i (S.X i))
    (hf : ∀ i, WHolo (f i) (closedBall 0 1))
    (hr : ∀ w : ι → Circle, Pass P (fun i => f i (w i) : S.At) ε)
    (z : ι → ℂ) (hz : ∀ i, z i ∈ closedBall (0 : ℂ) 1) :
    Pass P (fun i => f i (z i) : S.At) ε := by
  intro d b hb
  have h (i : ι) (hi : Probe (S.rot i) (d.Δ i)) :
      ∃ w : Circle, d.Δ i (f i (z i)) ≤ d.Δ i (f i w) := by
    obtain ⟨w, hw⟩ := hi.rim (hf i)
    exact ⟨w, hw _ (hz i)⟩
  choose! w hw using h
  refine le_trans ?_ (hr w d b hb)
  exact B.root.eval_mono (d.ok.mono hw)

abbrev turnBy (g : GaussianGL) (x : S.At) : S.At :=
  fun i => S.act i g (x i)

private lemma turn_hot (g : GaussianGL) (S : Strand B) :
    turnBy g S.hot = S.hot :=
  funext fun i => (B.arena i).run_anchor _ _

private lemma turn_mate (g : GaussianGL) (x : S.At) {T : Strand B} (y : T.At) :
    turnBy g (mate x y) = mate (turnBy g x) (turnBy g y) :=
  funext fun i => run_par (S.rot i g) (T.rot i g) (x i) (y i)

lemma Steady.movement (hx : Steady P x) (g : GaussianGL)
    (h : ∀ (T : Strand B) (y : T.At), P y → StateFamily.sq (turnBy g y) y = 0) :
    StateFamily.sq (turnBy g x) x = 0 := by
  rw [← StateFamily.distRoot_eq_zero_iff]
  apply le_antisymm _ (StateFamily.distRoot_nonneg ..)
  rw [← x.distRoot_self]
  refine trim_gap ?_
  intro ε he
  change StateFamily.distRoot (turnBy g x) x ≤ x.distRoot x + algebraMap ℝ _ ε
  rw [StateFamily.distRoot_self]
  obtain ⟨T, ht⟩ := hx ε he
  let d : Trial (S.prod T) :=
    ⟨_, .of_forall fun i => Probe.movement ((S.prod T).rot i) g⟩
  have hpass : StateFamily.distRoot (turnBy g (mate x T.hot)) (mate x T.hot) ≤ 0 + algebraMap ℝ _ ε :=
    ht d 0 fun y hy => ((StateFamily.distRoot_eq_zero_iff ..).mpr (h _ y hy)).le
  rwa [turn_mate, turn_hot, d_mate_right] at hpass

/-- A way of producing small spin probes for arbitrary tolerance -/
def HasSpinner (P : BaseFam B) [∀ i, (B.arena i).Buffered] (g : GaussianGL) : Prop :=
  ∀ (S : Strand B), ∀ ε > (0 : ℝ), ∃ d : Trial S,
    (∀ᶠ i in B.U, ∀ x, VanishingTail x (S.hot i) →
      LengthTransfer.TangentBound (S.hot i) x (S.rot i g) (3 * d.Δ i x)) ∧
    ∀ x, P x → d.val x ≤ algebraMap ℝ _ ε

/-- Macroscopically vanishing spin -/
def SpinFree (x : S.At) (g : GaussianGL) : Prop :=
  ∀ ε > (0 : ℝ), ∃ r : ι → ℝ,
    (∀ᶠ i in B.U, LengthTransfer.TangentBound (S.hot i) (x i) (S.rot i g) (r i)) ∧
    ∃ w ≤ ε, B.root.eval r = algebraMap ℝ _ w

private lemma unpad_spin (x : S.At) {T : Strand B} (i : ι) (g : GaussianGL) (r : ℝ)
    (h : LengthTransfer.TangentBound ((S.prod T).hot i) (mate x T.hot i) ((S.prod T).rot i g) r) :
    LengthTransfer.TangentBound (S.hot i) (x i) (S.rot i g) r := by
  intro ε he
  obtain ⟨t, ht, hd⟩ := h ε he
  rw [hot_prod, mate_apply, mate_apply,
    chord_pack (S.hot i) (x i) (T.hot i) (T.hot i), chord_same] at hd
  let p := chord (S.hot i) (x i) t
  change dist (run (S.rot i g ⨷ T.rot i g) (p ⊠ T.hot i)) (p ⊠ T.hot i) ≤ _ at hd
  have heq : run (T.rot i g) (T.hot i) = T.hot i := (B.arena i).run_anchor _ _
  rw [run_par, heq, dist_pack_right] at hd
  exact ⟨t, ht, hd⟩

lemma Steady.spin_free [∀ i, (B.arena i).Buffered] (hx : Steady P x) {g : GaussianGL}
    (h : HasSpinner P g)
    (hl : ∀ᶠ i in B.U, VanishingTail (x i) (S.hot i)) :
    SpinFree x g := by
  intro ε he
  have ht : 0 < ε / 6 := by positivity
  obtain ⟨T, htpass⟩ := hx _ ht
  obtain ⟨d, hd, hok⟩ := h (S.prod T) _ ht
  let y := mate x T.hot
  refine ⟨fun i => 3 * d.Δ i (y i), ?_, ?_⟩
  · filter_upwards [hl, hd] with i hli hdi
    apply unpad_spin (T := T)
    apply hdi
    rw [hot_prod, mate_apply, mate_apply]
    exact hli.pack (.refl _)
  · have hu : d.val y ≤ algebraMap ℝ _ (ε / 6 + ε / 6) := by
      rw [map_add]
      exact htpass d _ hok
    obtain ⟨u, ⟨-, hu'⟩, eu⟩ := B.root.read_nonneg (d.val_nonneg _) hu
    exact ⟨3 * u, by linarith, by rw [Scale.eval_const_mul, eu, map_mul]⟩

end EllipticTest

end OAI.NumberTheory.Transcendence.Schanuel
