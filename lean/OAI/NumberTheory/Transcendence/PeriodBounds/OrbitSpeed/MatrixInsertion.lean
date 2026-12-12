module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DilationSpeed
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.ComplexTensor

/-!
# Inserting matrices on chosen slots

Adaptation of the two-wire spectator reduction in FlagInterpolation.Terminal to
infinitesimal distances, with the chosen slots of arbitrary finite size.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Matrix NormedSpace Filter
open scoped Matrix.Norms.Frobenius Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ]

-- As Cube.Bands amp_entries etc.; also Cut.Minor frob_sq.
lemma frob_sq (a : Matrix ι κ ℂ) : ‖a‖^2 = ∑ i, ∑ j, ‖a i j‖^2 := by
  simp only [frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

lemma frob_entry (a : Matrix ι κ ℂ) (i j) : ‖a i j‖ ≤ ‖a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq]
  exact Finset.single_le_sum (f := fun j => ‖a i j‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j) |>.trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖a i j‖^2) (fun _ _ => by positivity) (Finset.mem_univ i))

lemma frob_reindex (e : ι ≃ κ) (a : Matrix ι ι ℂ) :
    ‖reindex e e a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frob_sq, frob_sq]
  exact Fintype.sum_equiv e.symm _ _ fun _ => Fintype.sum_equiv e.symm _ _ fun _ => rfl

variable [Digit] {A : Arena} {t : Therm}

structure Slot (x : ComplexState A t ι) (y : ComplexState A t κ) where
  rest : Type
  [fin : Fintype rest]
  [dec : DecidableEq rest]
  e : (ι ⊕ rest) ≃ κ
  spectator : ComplexState A t rest
  eqn : (x.ctensor spectator).creindex e = y

attribute [scoped instance] Slot.fin Slot.dec

namespace Slot

variable {x : ComplexState A t ι} {y : ComplexState A t κ}
variable (r : Slot x y)

def pos (i : ι) := r.e (.inl i)

def enter (z : ComplexState A t ι) := (z.ctensor r.spectator).creindex r.e

def lin : Matrix ι ι ℂ →L[ℝ] Matrix κ κ ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun g := reindex r.e r.e (fromBlocks g 0 0 0)
    map_add' := fun a b => by
      change _ = reindex r.e r.e (fromBlocks a 0 0 0 + fromBlocks b 0 0 0)
      simp [fromBlocks_add]
    map_smul' := fun c a => by
      change _ = reindex r.e r.e (c • fromBlocks a 0 0 0)
      simp [fromBlocks_smul] }

def lift : Matrix ι ι ℂ → Matrix κ κ ℂ :=
  fun g => reindex r.e r.e (fromBlocks g 0 0 1)

lemma lin_def (a) : r.lin a = reindex r.e r.e (fromBlocks a 0 0 0) := rfl

lemma norm_lin (a) : ‖r.lin a‖ = ‖a‖ := by
  rw [lin_def, frob_reindex, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frob_sq, frob_sq]
  simp

lemma affine (a b) : r.lift (a+b) = r.lift a + r.lin b := by
  change reindex _ _ _ = reindex r.e r.e (fromBlocks a 0 0 1 + fromBlocks b 0 0 0)
  simp [fromBlocks_add]

lemma smooth : ContDiff ℝ 1 r.lift := by
  rw [show r.lift = fun a => r.lift 0 + r.lin a by ext g : 1; simpa using r.affine 0 g]
  exact contDiff_const.add r.lin.contDiff

lemma deriv (a) : HasFDerivAt r.lift r.lin a := by
  rw [show r.lift = fun a => r.lift 0 + r.lin a by ext g : 1; simpa using r.affine 0 g]
  exact r.lin.hasFDerivAt.const_add _

variable [DecidableEq ι] [DecidableEq κ]

lemma lift_det (a) : (r.lift a).det = a.det := by simp [lift]

lemma lift_one : r.lift 1 = 1 := by simp [lift]

lemma lin_single (i j : ι) (z : ℂ) : r.lin (single i j z) = single (r.pos i) (r.pos j) z := by
  rw [lin_def]
  ext u v : 2
  obtain ⟨u, rfl⟩ := r.e.surjective u
  obtain ⟨v, rfl⟩ := r.e.surjective v
  cases u <;> cases v <;> simp [reindex_apply, pos, single_apply]

variable [StateLaws] [A.FlagInterpolation] [A.Fold]

omit [DecidableEq ι] [DecidableEq κ] [StateLaws] [A.FlagInterpolation] [A.Fold] in
lemma emit : r.enter x = y := r.eqn

omit [DecidableEq ι] [DecidableEq κ] in
lemma isometry : Isometry r.enter := by
  refine Isometry.of_dist_eq fun z w => ?_
  rw [enter, enter, (StateSpace.isometry_creindex _).dist_eq,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, StateSpace.sq_ctensor]; simp

lemma lift_wire {a : Matrix ι ι ℂ} (ha : a.det ≠ 0) :
    y.wire (r.lift a) = r.enter (x.wire a) := by
  refine (congrArg (StateSpace.wire (r.lift a)) r.eqn.symm).trans ?_
  rw [lift, StateSpace.wire_creindex, StateSpace.wire_ctensor ha vet_one, StateSpace.wire_one]; rfl
  simp [ha]

lemma lift_sway {a : Matrix ι ι ℂ} (ha : a.det ≠ 0) :
    sway y (r.lift a) = sway x a := by
  rw [sway, lift_wire r ha, sway, ← r.isometry.dist_eq (x.wire a), r.emit]

lemma thrust {a : Matrix ι ι ℂ} {B} (h : OrbitDisplacementBound x a B) :
    OrbitDisplacementBound y (r.lin a) B :=
  thrust_of_path ((r.deriv _).comp_hasDerivAt _ (MExp.deriv_zero ℝ a))
    (by simp [lift_one]) (.of_forall fun s => by
      rw [Function.comp_apply, lift_sway r (vet_exp _)]
      exact h s)

include r in
lemma orbit {B} (h : OrbitBound y B) : OrbitBound x B := by
  have t := (r.deriv 1).continuousAt.tendsto
  rw [lift_one] at t
  refine ⟨h.1, fun ε hε => ?_⟩
  filter_upwards [t.eventually (h.2 ε hε), vet_thick vet_one] with a ha ha'
  rw [← sway, ← lift_sway r ha', ← r.norm_lin]
  rw [← sub_eq_of_eq_add' (show r.lift a = 1 + r.lin (a-1) by simpa [lift_one] using r.affine 1 (a-1))]
  exact ha

end Slot

variable [StateLaws] [A.FlagInterpolation] [A.Fold]

lemma slot_exists (f : κ → ComplexState A t Unit) {s : ι → κ} (hs : Function.Injective s) :
    ∃ r : Slot (StateSpace.cfamily (f ∘ s)) (StateSpace.cfamily f), r.pos = s := by
  classical
  let e := ((Equiv.ofInjective s hs).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range s))
  refine ⟨{
    rest := _
    e := e
    spectator := StateSpace.cfamily (fun j => f (e (.inr j)))
    eqn := ?_ },rfl⟩
  rw [show f ∘ s = fun i => f (e (.inl i)) from rfl,
    ← StateSpace.cfamily_sum (fun i => f (e i)), StateSpace.creindex_cfamily]
  simp

lemma one_slot (f : κ → ComplexState A t Unit) (i : κ) :
    ∃ r : Slot (f i) (StateSpace.cfamily f), r.pos () = i := by
  have h := slot_exists f (Function.injective_of_subsingleton (fun _ : Unit => i))
  rw [StateSpace.cfamily_unit] at h
  exact h.imp fun r hr => congrFun hr ()

lemma two_slot (f : κ → ComplexState A t Unit) {i j : κ} (hne : i ≠ j) :
    ∃ r : Slot (pair (f i) (f j)) (StateSpace.cfamily f), r.pos false = i ∧ r.pos true = j := by
  have h := slot_exists f (s := pick i j)
    (by rintro (_|_) (_|_) <;> simp [pick, hne, hne.symm])
  rw [show f ∘ pick i j = pick (f i) (f j) by funext k; cases k <;> rfl] at h
  exact h.imp fun r hr => ⟨congrFun hr false, congrFun hr true⟩

variable [DecidableEq ι] {f : ι → ComplexState A t Unit}
  {a b : ComplexState A t Unit} {B : ℝ}

lemma family_move (f : ι → ComplexState A t Unit) {i j : ι} (hne : i ≠ j) (z : ℂ) :
    sway (StateSpace.cfamily f) (1 + single i j z) = move (f i) (f j) z := by
  obtain ⟨r, hi, hj⟩ := two_slot f hne
  have h := r.lift_sway (vet_upper z)
  calc
    _ = sway (StateSpace.cfamily f) (r.lift (upper z)) := by
      rw [upper_single, Slot.affine, Slot.lift_one, Slot.lin_single, hi, hj]
    _ = _ := h

lemma lower_eq (a b : ComplexState A t Unit) (z : ℂ) :
    dist ((pair b a).wire (lower z)) (pair b a) = move a b z := by
  rw [lower_single]
  exact family_move (pick b a) (by decide : true ≠ false) z

lemma family_dial (h : OrbitBound (StateSpace.cfamily f) B) (i : ι) : DilationSpeedBound (f i) B :=
  node_dial ((one_slot f i).choose.orbit h)

lemma pair_dial (h : OrbitBound (pair a b) B) : DilationSpeedBound a B :=
  family_dial (f := pick a b) h false

lemma family_pair (h : OrbitBound (StateSpace.cfamily f) B) {i j : ι} (hne : i ≠ j) :
    OrbitBound (pair (f i) (f j)) B :=
  (two_slot f hne).choose.orbit h

lemma pair_rev (h : OrbitBound (pair a b) B) :
    OrbitBound (pair b a) B :=
  family_pair (f := pick a b) h (i := true) (j := false) (by decide : true ≠ false)

lemma thrust_entry {i j : ι} (hne : i ≠ j) (h : ShearBound (f i) (f j) B) (z : ℂ) :
    OrbitDisplacementBound (StateSpace.cfamily f) (single i j z) (B * ‖z‖) := by
  obtain ⟨r,hi,hj⟩ := two_slot f hne
  simpa [Slot.lin_single, hi, hj] using r.thrust ((shear_thrust.mp h).2 z)

lemma thrust_diag {i : ι} (hm : (f i).Maxwell) (h : DilationSpeedBound (f i) B) (z : ℂ) :
    OrbitDisplacementBound (StateSpace.cfamily f) (single i i z) (B * ‖z‖) := by
  obtain ⟨r,hi⟩ := one_slot f i
  have := r.thrust (h.scalar hm z)
  rwa [show z • (1 : Matrix Unit Unit ℂ) = single () () z by ext ⟨⟩ ⟨⟩; simp,
    Slot.lin_single,hi] at this

lemma family_of (f : ι → ComplexState A t Unit)
    (h0 : 0 ≤ B) (h : ∀ i, (f i).Maxwell) (hd : ∀ i, DilationSpeedBound (f i) B)
    (hs : ∀ i j, i ≠ j → ShearBound (f i) (f j) B) :
    OrbitBound (StateSpace.cfamily f) ((Fintype.card ι : ℝ) ^ 2 * B) := by
  refine orbit_iff.mpr ⟨by positivity, fun g => ?_⟩
  suffices OrbitDisplacementBound (StateSpace.cfamily f) g (∑ _ : ι, ∑ _ : ι, B * ‖g‖) by
    simpa [sq, mul_assoc] using this
  nth_rw 1 [matrix_eq_sum_single g]
  refine OrbitDisplacementBound.sum _ _ _ fun i _ => OrbitDisplacementBound.sum _ _ _ fun j _ => ?_
  refine OrbitDisplacementBound.mono ?_ (mul_le_mul_of_nonneg_left (frob_entry _ i j) h0)
  obtain rfl | hne := eq_or_ne i j
  · exact thrust_diag (h i) (hd i) _
  · exact thrust_entry hne (hs i j hne) _

lemma pair_of (ha : a.Maxwell) (hb : b.Maxwell)
    (ha' : DilationSpeedBound a B) (hb' : DilationSpeedBound b B)
    (hab : ShearBound a b B) (hba : ShearBound b a B) :
    OrbitBound (pair a b) (4 * B) := by
  rw [pair, show (4 : ℝ) = (Fintype.card Bool : ℝ)^2 by norm_num]
  apply family_of _ ha'.1
  · exact Bool.rec ha hb
  · exact Bool.rec ha' hb'
  · exact Bool.rec (Bool.rec (fun h => (h rfl).elim) (fun _ => hab))
      (Bool.rec (fun _ => hba) (fun h => (h rfl).elim))

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
