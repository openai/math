module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PriceLifting
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixCosts

/-!
# Passage from matrix to prism

Convenience for theta gates on fraction labels and ghost.
CoverCompactification-continuity/multiplication and descent similar to baton in
SurfaceEnergy/FieldRecovery/OrbitAsymmetry (inherit all credits), here for general alphabets.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open ThetaGates (Mat ctrl)

variable {Q X : Type} [Fintype Q] [DecidableEq Q]

open Classical in
def unitOrOne (g : Mat Q) : ComplexGL Q :=
  if h : IsUnit g then h.unit else 1

lemma shroud_val {g : Mat Q} (h : IsUnit g) : (unitOrOne g).val = g := by
  rw [unitOrOne, dite_eq_left h]; rfl

lemma shroud_mul {g k : Mat Q} (h : IsUnit g) (p : IsUnit k) :
    unitOrOne (g*k) = unitOrOne g * unitOrOne k :=
  Units.ext (by rw [Units.val_mul, shroud_val h, shroud_val p, shroud_val (h.mul p)])

open scoped Matrix.Norms.L2Operator in
lemma shroud_cont : ContinuousOn (unitOrOne (Q := Q)) {g | IsUnit g} := by
  apply Units.isOpenEmbedding_val.isInducing.continuousOn_iff.mpr
  exact continuousOn_id.congr fun _ h => shroud_val h

lemma shroud_uni {g : Mat Q} (h : g ∈ unitary (Mat Q)) : Uni (unitOrOne g) := by
  rw [Uni, shroud_val (isUnit_iff_exists_inv'.mpr ⟨star g, h.1⟩)]
  exact h

def unitsOrOne (g : X → Mat Q) : X → ComplexGL Q := fun x => unitOrOne (g x)

lemma shroudAll_val {g : X → Mat Q} (h : IsUnit g) (x : X) :
    (unitsOrOne g x).val = g x := shroud_val (h.apply x)

lemma shroudAll_mul {g k : X → Mat Q} (h : IsUnit g) (p : IsUnit k) :
    unitsOrOne (g*k) = unitsOrOne g * unitsOrOne k := funext fun x => shroud_mul (h.apply x) (p.apply x)

lemma shroudAll_cont : ContinuousOn (unitsOrOne (Q := Q) (X := X)) {g | IsUnit g} :=
  continuousOn_pi.mpr fun x => shroud_cont.comp (continuous_apply x).continuousOn
    fun _ h => IsUnit.apply h x

variable [Fintype X] [DecidableEq X]

lemma shroudAll_ctrl {g : X → Mat Q} (h : IsUnit g) :
    (block (unitsOrOne g)).val = ctrl g := by
  ext
  rw [block_apply, ThetaGates.ctrl_apply, shroudAll_val h]

variable [Nonempty X] [Nonempty Q]

section
open scoped Matrix.Norms.Elementwise

variable {F : ThermalInput} {n : ℕ}
  {S : Safe F.b.arch → Type*} [Wires S] [∀ Y, MetricSpace (S Y)]
  {A : Set (S (F.page n (X × Q)))} {r : ℝ}

lemma Modest.wholo_shroud [IsometricGates S] [Nice S] [∀ Y, WSpace (S Y)] [Measured S]
    [DiskSpace (S (F.page n (X × Q)))]
    (m : Modest A r) {K : Set ℂ} {u : ℂ → S (F.page n (X × Q))} (hu : WHolo u K)
    (ha : Set.MapsTo u K A) {g : ℂ → X → Mat Q}
    (unit : ∀ z ∈ K, IsUnit (g z)) (gh : DifferentiableOn ℂ g K) :
    WHolo (fun z => travel (unitsOrOne (g z)) (u z)) K := by
  refine m.wholo hu ha (shroudAll_cont.comp gh.continuousOn unit) (fun x i j => ?_)
  apply DifferentiableOn.analyticOnNhd _ isOpen_interior
  have e : DifferentiableOn ℂ (fun z => g z x i j) K := by fun_prop
  refine (e.congr (fun z hz => by rw [shroudAll_val (unit z hz)])).mono interior_subset

lemma Modest.compact_shroud (m : Modest A r) {K : Set (X → Mat Q)} (hk : IsCompact K)
    (unit : ∀ g ∈ K, IsUnit g) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g ∈ K, ∀ h ∈ K, ∀ a ∈ A,
        dist (travel (unitsOrOne g) a) (travel (unitsOrOne h) a) ≤ C * dist g h ^ r := by
  let D : ℝ := (Fintype.card Q : ℝ) * Fintype.card Q
  have d : 0 ≤ D := by unfold D; positivity
  obtain ⟨B,b,u⟩ := box_of_compact (hk.image_of_continuousOn
    (shroudAll_cont.mono fun g w => unit g w))
  obtain ⟨C,c,v⟩ := m.est b
  refine ⟨C * D ^ r, by positivity, ?_⟩
  intro g hg h hh a ha
  rw [mul_assoc, dist_eq_norm, ← Real.mul_rpow d (norm_nonneg _)]
  have near : Near (D * ‖g - h‖) (unitsOrOne g) (unitsOrOne h) := by
    intro x
    rw [shroudAll_val (unit _ hg), shroudAll_val (unit _ hh)]
    exact Matrix.l2_opNorm_le_of_entry _ (fun i j =>
      (Matrix.norm_entry_le_entrywise_sup_norm _).trans (norm_le_pi_norm (g-h) x))
  exact v (fun _ => unitsOrOne g) (fun _ => unitsOrOne h) (fun _ => u ⟨_,hg,rfl⟩)
    (fun _ => u ⟨_,hh,rfl⟩) _ (by positivity) (fun _ => near) _ ha
end

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  (n : ℕ) (b t v : ℝ)

lemma ride_coolant {u : ComplexGL Q} (hu : Uni u) :
    run (ride F n u) (quantumWire F n Q v) = quantumWire F n Q v :=
  coolant_haar F n Q v (wind F n fun _ => u) (fun _ => uni_spread fun _ => hu)

lemma travel_reader {u : ComplexGL Q} (hu : Uni u) :
    travel (fun _ => u) (reader F n X Q b t v) = reader F n X Q b t v := by
  rw [travel,block_const,ride_kron,reader,run_seq,run_seq, run_inv,
    run_par,ride_one,run_id,ride_coolant _ _ _ hu]

lemma map_reader (e : Equiv.Perm X) :
    run (F.mapG n (e.prodCongr (Equiv.refl Q))) (reader F n X Q b t v) =
      reader F n X Q b t v := by
  -- Like Schanuel.ComplexGL.Fourier hperm
  have p : perm (e.prodCongr (Equiv.refl Q)) = (perm e).kronecker 1 := by
    ext ⟨i,d⟩ ⟨j,k⟩
    rw [kron_apply]
    simp [Matrix.one_apply, ite_and]
    split_ifs <;> rfl
  rw [← ride_perm, p, ride_kron, reader, run_seq, run_seq, run_inv, run_par,
    ride_one, run_id, ride_perm, F.map_flask]

lemma travel_change {g k : X → Mat Q} (hg : IsUnit g) (hk : IsUnit k)
    (e : Equiv.Perm X) (π : Equiv.Perm (X × Q)) {u : Mat Q} (hu : u ∈ unitary (Mat Q))
    (m : ctrl k * (ThetaGates.perm (e.prodCongr (Equiv.refl Q)) * ctrl (fun _ => u))
      = ThetaGates.perm π * ctrl g) :
    travel (unitsOrOne k) (reader F n X Q b t v) =
      run (F.mapG n π) (travel (unitsOrOne g) (reader F n X Q b t v)) := by
  have uk : IsUnit (fun _ : X => u) :=
    Pi.isUnit_iff.mpr fun _ => isUnit_iff_exists_inv'.mpr ⟨star u,hu.1⟩
  have r : block (unitsOrOne k) * (perm (e.prodCongr (Equiv.refl Q)) *
      block (unitsOrOne (fun _ => u))) = perm π * block (unitsOrOne g) :=
    Units.ext (by rw [Units.val_mul, shroudAll_ctrl hk, Units.val_mul,
      shroudAll_ctrl uk, Units.val_mul, shroudAll_ctrl hg]; exact m)
  rw [← ride_perm, travel, travel, ← run_seq, ← ride_mul, ← r, ride_mul, ride_mul,
    run_seq, run_seq, ride_perm]
  change _ = run _ (run _ (travel (fun _ => unitOrOne u) _))
  rw [travel_reader _ _ _ _ _ (shroud_uni hu), map_reader]

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
