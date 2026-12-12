
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.PartialRotation
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoarsePartition

/-!
# Finite rotations

Assembly of the finite rotation estimates for activated states.
See IntegralVariation (`layers`), at the level of a more general hull
of products of generating readings. Includes the passage from
tests to tail splits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena StateSpace Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT ThermalShift
open scoped Alphabet

namespace Pool

variable [Digit] {A : Arena} {t : Therm}

lemma reading_pi {I : Type} [f : Finite I]
    {X Y : I → Type} [∀ i, Alphabet (X i)]
    (g : (i : I) → X i → Y i) :
    packPi (fun i => reading A t (g i)) =
      reading A t (fun x i => g i (x i)) := by
  induction I, f using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel I i ih =>
    rw [packPi_splitAt _ i, ih (X := fun j => X j) (fun j => g j),
      reading_pack, reading_run]
    exact CuspComparison.reread_congr t.le
      (fun {_ _} e => (Equiv.piSplitAt i Y).injective e)
      (fun {_ _} e => congrArg (Equiv.piSplitAt i Y) e)

lemma disk_pi {I : Type} [Finite I] {X : I → Type}
    {S : (i : I) → Set (A (X i))}
    {s : Set (A ((i : I) → X i))}
    (ds : DiskClosed s)
    (seed : ∀ x, (∀ i, x i ∈ S i) → packPi x ∈ s)
    (x : (i : I) → A (X i)) (hx : ∀ i, x i ∈ diskHull (S i)) :
    packPi x ∈ s := by
  classical
  cases nonempty_fintype I
  suffices h : ∀ t : Finset I, ∀ y, (∀ i ∈ t, y i = x i) →
      (∀ i ∉ t, y i ∈ S i) → packPi y ∈ s from h .univ x (by simp) (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using seed
  | @insert i t hi ih =>
    intro y eq mem
    rw [packPi_splitAt y i, eq i (by simp)]
    have d := ds.preimage (isometry_run (Equiv.piSplitAt i X).symm) (PreservesInterpolation.wMap_run _)
    have d' := d.preimage (isometry_pack_right (packPi fun j : {j // j ≠ i} => y j.val))
      (StateCross.wMap_right PreservesInterpolation.wMap_pack _)
    refine d'.hull ?_ (hx i)
    intro z hz
    have main := ih (Function.update y i z) (fun j hj => by
      have ne : j ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne ne, eq j (Finset.mem_insert_of_mem hj)]) (fun j hj => by
        by_cases e : j = i
        · subst j
          rwa [Function.update_self]
        rw [Function.update_of_ne e]
        exact mem j (by simp [e,hj]))
    rwa [packPi_splitAt _ i, Function.update_self,
      show (fun j : {j // j ≠ i} => Function.update y i z j) = (fun j : {j // j ≠ i} => y j) from
        funext fun j => Function.update_of_ne j.2 ..] at main

section
variable [A.FlagInterpolation] [A.Fold] [HeatFacts]
  {ι : Type} [Fintype ι] (κ : Type) [Fintype κ] {R n : ℕ}
  {v : A (innerLabels ι R)}

lemma pile_in_chorus (w : κ → A (innerLabels ι R)) (hw : ∀ j, Heats t (w j))
    (h : (Region.dark R).all ι ≤ radial n) :
    (radial n).pile (fun j => raw t (w j) n) ∈ diskHull (chorus A t κ h) := by
  refine disk_pi
    ((diskClosed_diskHull (chorus A t κ h)).preimage
      (isometry_run (radial n).rows.symm.toEquiv) (PreservesInterpolation.wMap_run _))
    ?_ (fun j => raw t (w j) n)
    (fun j => (rawOn_heats (A := A) (t := t) h).le ⟨_,hw j,rfl⟩)
  intro x hx
  choose Y F eq using hx
  refine subset_diskHull _ ⟨Y, F, ?_⟩
  erw [funext eq, reading_pi, reading_run]
  rfl

lemma in_chorus (hv : Heats t v) (h : (Region.dark R).all ι ≤ radial n) :
    (radial n).pile (fun _ => raw t v n) ∈ diskHull (chorus A t κ h) :=
  pile_in_chorus κ (fun _ => v) (fun _ => hv) h

lemma raw_distance [AmbientSpace.AmbientFacts] (h : (Region.dark R).all ι ≤ radial n) :
    dist ((radial n).pile (fun _ : κ => raw t v n)) ((radial n).step A t 0) =
      √(Nat.card κ) * dist (AmbientSpace.embed t v) (AmbientSpace.step A t ι 0) := by
  have single : dist (raw t v n) ((radial n).step A t 0) =
      dist (AmbientSpace.embed t v) (AmbientSpace.step A t ι 0) := by
    have e : AmbientSpace.step A t ι 0 = AmbientSpace.embed t ((radial n).step A t 0) :=
      AmbientSpace.steps_embed _ (fun i => by change -(n:ℤ) ≤ 0; omega)
        (fun i => by change 0 ≤ (n:ℤ); omega)
    rw [e, ← embed_rawOn v h, (AmbientSpace.isometry_embed _).dist_eq]
    rfl
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  erw [DigitBand.step_pile, DigitBand.sq_pile, mul_pow, Real.sq_sqrt (by positivity), ← single]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  rfl

end

variable [A.FlagInterpolation] [A.Fold]

/-- Use the step cost with spectator through Reynolds. -/
lemma step_pass [PoolPass] {X : Type} [Alphabet X] [AddCommGroup X]
    (p : Equiv.Perm X) (u : ℝ) (x step : A X) (d : ℝ)
    (h : ∀ (Y : Type) [Alphabet Y] (s : Y → X),
      dist (poolTurn u p step s) (A.anchor Y u ⊠ step) ≤ d) :
    dist (run p (reynolds u x)) step ≤ dist x step + d := by
  refine PoolPass.pass_fee u p x (fun y => dist y step) 1 ?_
  intro Y _
  -- Inline StateSpace/Step/Motion/Rate.fee_dist to avoid larger import.
  refine ⟨fun z => dist z (A.anchor Y u ⊠ step), ⟨.dist_left _, .closedBall _⟩,
    fun _ => (dist_pack_left ..).ge, fun s =>
      (dist_triangle ..).trans (add_le_add ?_ (h Y s))⟩
  rw [poolTurn, poolTurn, dist_run, dist_run, dist_pack_left]

lemma split_of_tests [DigitBand.CropFacts]
    {ι κ : Type} [Fintype ι] [Fintype κ] {R i n : ℕ}
    {x y : A (box (κ × ι) n)} {δ ε : ℝ}
    (h : tests t R i x δ) (near : dist x y ≤ ε) (hy : Upper t.u y) :
    (radial n).Split t .low (cutoff R i) y (δ + 4 * ε) ∧
    (radial n).Split t .high i y (δ + 4 * ε) := by
  have g : 2 * ε + δ ≤ δ + 4 * ε := by linarith [dist_nonneg.trans near]
  refine ⟨rinse_low _ ((toll_approx ?_ h.1).trans g), mist_high _ hy ((toll_approx ?_ h.2).trans g)⟩
  all_goals rwa [dist_pack_right, dist_comm]

end Pool
open Pool

theorem StateSpace.Rotation.of_prerequisites [Arena.Facts] [DigitBand.CropFacts] [HeatFacts]
    [AmbientSpace.AmbientFacts] [CodeFacts] [PoolPass] [StepMotion] :
    Rotation := by
  constructor
  intro _ ι _ _ w
  obtain ⟨c,pos,fee⟩ := StepMotion.step_code 1
  obtain ⟨a,est⟩ := layers ι w
  refine ⟨a, c * w * √(Nat.card ι), ?_⟩
  intro A _ _ t tw R v hv κ _ _ g ort p hp i ε he
  filter_upwards [fee (orth_det ort) (orth_l2 ort) hp,
    est (A := A) tw R i κ g ort hp, eventually_ge_atTop R] with n cost bills nR
  intro rawPower x δ y near caps
  have h : (Region.dark R).all ι ≤ radial n := CuspComparison.Straddles.radial' nR
  refine ⟨?_, split_of_tests (bills h _ (in_chorus κ hv h)) near caps.upper⟩
  refine (dist_triangle _ x _).trans ?_
  rw [dist_comm y x]
  refine (add_le_add near (step_pass (p n) t.u rawPower ((radial n).step A t 0)
    _ (fun _ _ s => (cost t).2 s))).trans ?_
  unfold rawPower
  rw [raw_distance κ h, Nat.card_prod, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  linear_combination c * √(Nat.card κ) * √(Nat.card ι) * tw + 2 * he.le

end OAI.NumberTheory.Transcendence.PeriodBounds
