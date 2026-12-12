module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.DistributedCopies
import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Orbit
import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.ProjectionLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueProjection
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.PairIsometry

/-!
# Scattering and the two-copy test

* Scattering: in the completed stack, project by finite permutation
  groups. Use the fixed-point identification from Supply via saturation.
* Two copies: shortcut via **midpoint** averaging (reuse Skim).
  Keep x, replace the second copy by skimming out its A register.
  The remaining wake displacement is no bigger. This reduces the
  two-copy test to the fresh test!
  Cf. also OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle, exact split_of_cross.
* Dilution: compare Tray.dilutes in Current.Anneal (running means).
  Our analogue uses barycenters. Final distance algebra as there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology SurfaceEnergy
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Supply
variable {R : Type 1} [GateSystem R] [Coherent R] {A B : R}
variable {X : R → Type 1} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X]

open Particle

theorem twoSwap_holds : TwoSwap where
  split {R} _ _ {X} _ _ _ _ _ _ _ {A B} _ _ x := by
    let p : Particle X (A ◇ B) := ⟨unitR, vac, x ⊠ vac⟩
    let q : Particle X B := ⟨A, Classical.arbitrary _, run swapG x⟩
    let z := skim q
    obtain ⟨u, hu⟩ := Saturated.split x z
    refine ⟨u, z, hu.trans ?_⟩
    rw [dist_comm (x ⊠ z), ← show skim (p.tens q) = x ⊠ z from by
      rw [skim_tens, show skim p = x from skim_pack ..]]
    apply ResidueMatch.dist_le
    refine ⟨idG, run_id _, le_of_eq ?_⟩
    dsimp +instances only [p, q, tens, crossG, weaveG, wakeG]
    dist_circuit

private lemma signed (x : X (A ◇ B)) (b : X B)
    (g h : B ⇝ B) (hg : run g b = b) (hh : run h b = b) :
    dist (run (wakeG ⨟ (idG ⨷ g) ⨷ h) (x ⊠ b)) (x ⊠ b) =
      dist (x ⊠ b) (run wakeG (x ⊠ b)) := by
  have eq : run (wakeG ⨟ (idG ⨷ g) ⨷ h) (x ⊠ b) =
      run (idG ⨷ h) (run wakeG (x ⊠ run g b)) := by
    unfold wakeG; circuit
  rw [eq, hg, ← dist_run (idG ⨷ h) (x ⊠ b) (run wakeG (x ⊠ b)), run_par, run_id, hh,
    dist_comm]

section Dilution

open scoped unitInterval
variable {D : Type 1} {C : R}

omit [Coherent R] [IsometricGates X] in
private lemma patch_dist [Nice X] (x b : X B) (l : Layout (fun _ => B) (Places D) C) :
    dist (l.patch fun _ => b) (l.patch fun _ => x) ^ 2 = l.bag.card * dist b x ^ 2 := by
  induction l with
  | nil => simp
  | one => simp
  | pair _ _ ih jh => simp [sq_pack, ih, jh, add_mul]

variable [Nice X] [∀ A, Space (X A)] [∀ A, CompleteSpace (X A)] [Finite D] [Nonempty D]

omit [Coherent R] [IsometricGates X] in
private lemma dilution (x b : X B) : Dilution x b D := by
  have hD : 1 ≤ (Nat.card D : ℝ) := by exact_mod_cast Nat.card_pos (α := D)
  have hp := zero_lt_one.trans_le hD
  let t : I := ⟨_, inv_nonneg.mpr hp.le, inv_le_one_of_one_le₀ hD⟩
  refine ⟨t, rfl, fun l => ?_⟩
  dsimp only
  have ha : av (fun i : D => l.patch fun j => if i = j then x else b) =
      l.patch (fun _ => chord b x t) := by
    induction l with
    | nil => exact av_const _
    | @one j _ =>
      exact av_spike j (fun i => if i = j then x else b)
        (ite_eq_left rfl) (fun _ h => ite_eq_right h) t rfl
    | pair _ _ ih jh => rw [Layout.patch, ← ih, ← jh, ← av_pack]; rfl
  refine ⟨ha, fun hc => (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  rw [ha, patch_dist, hc, dist_comm, dist_chord_left, div_pow, Real.sq_sqrt hp.le]
  dsimp [t]
  field_simp

end Dilution

section Shelters

variable (b : X B) (x : X (A ◇ B)) {m n : ℕ}
private abbrev U := ULift.{1} ℕ

private lemma lob_throw (f : U ↪ U) (j : ℕ) :
    lob b f (throwAt b x j) = throwAt b x (f ⟨j⟩).down :=
  (pile b).move_put _ _ _

private lemma dist_throw (j) (u : X A) :
    dist (throwAt b x j) ((pile b).base Seats u) = dist x (u ⊠ b) := by
  rw [(pile b).base_eq (seat j), throwAt, ((pile b).put_iso _).dist_eq]
  rfl

private abbrev LocalPerm (n : ℕ) := {f : Equiv.Perm U // ∀ i, n < i.down → f i = i}

private lemma sheltered_eq (n) :
    sheltered (A := A) b n =
      {z | ∀ f : LocalPerm n, lob b f.val.toEmbedding z = z} :=
  Set.ext fun _ => ⟨fun h f => h _ f.2, fun h _ e => h ⟨_, e⟩⟩

private lemma closed_shelter (n) : IsClosed (sheltered (A := A) b n) := by
  rw [sheltered_eq]
  exact closed_fixed _ fun _ => (pile b).move_iso _

private lemma sheltered_anti : Antitone (sheltered (A := A) b) :=
  fun _ _ h _ he f hf => he f fun i hi => hf i (lt_of_le_of_lt h hi)

private lemma local_finite (f : LocalPerm n) :
    ∃ e : Equiv.Perm (Fin (n+1)), ∀ i, (f.1 ⟨i.val⟩).down = (e i).val := by
  have h (i : Fin (n+1)) : (f.1 ⟨i.val⟩).down < n+1 := by
    by_contra! h
    exact (not_le.mpr i.isLt) (by rw [f.1.injective (f.2 _ h)] at h; exact h)
  let g : Fin (n+1) → Fin (n+1) := fun i => ⟨_, h i⟩
  have inj : Function.Injective g := fun _ _ e =>
    Fin.ext (congrArg ULift.down (f.1.injective (ULift.ext _ _ (congrArg Fin.val e))))
  exact ⟨.ofBijective g (Finite.injective_iff_bijective.mp inj), fun _ => rfl⟩

private lemma local_throw (i : Fin (n+1)) :
    ∃ f : LocalPerm n, throwAt b x i.val = lob b f.val.toEmbedding (throwAt b x 0) := by
  have h (j : U) (hj : n < j.down) : Equiv.swap (⟨0⟩ : U) ⟨i.val⟩ j = j :=
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp at hj)
      (by rintro rfl; exact not_le_of_gt i.isLt hj)
  refine ⟨⟨_, h⟩, ?_⟩
  rw [lob_throw]
  simp

private lemma stable {z : BackYard b A} (hz : z ∈ ⋂ n, sheltered b n) :
    (pile b).Fixed z := by
  intro f hf
  obtain ⟨n, hn⟩ := (hf.2.image (fun i => i.2.down)).bddAbove
  let g : Equiv.Perm U := Equiv.ofBijective (f .unit) ⟨(f _).injective, hf.1 _⟩
  have h (i) (hi : n < i.down) : g i = i := by
    by_contra! e
    exact hi.not_ge (hn ⟨⟨.unit, i⟩, fun eq => e
      (congrArg (fun j : Sigma Seats => (j.2 : U)) eq), rfl⟩)
  exact Set.mem_iInter.mp hz n g h

private lemma contained (n) (u : X A) : (pile b).base Seats u ∈ sheltered b n :=
  fun _ _ => (pile b).move_base ..

variable [∀ A, Space (X A)]

private lemma scatter_proj (n) :
    Projects (sheltered b n) (throwAt b x 0) (scatter b x n) := by
  rw [sheltered_eq]
  refine av_projects _ (fun _ => (pile b).move_iso _) (local_throw b x) ?_
  intro f
  obtain ⟨e, he⟩ := local_finite f
  exact ⟨e, fun i => (lob_throw b x ..).trans (congrArg _ (he i))⟩

variable [∀ A, CompleteSpace (X A)]

private lemma placed (n) (t : pans B) (h : ∀ j : Fin (n+1), seat j.val ≤ t) :
    (pile b).put t (handful b x n t h) = scatter b x n := by
  unfold handful scatter throwAt
  rw [isometry_av ((pile b).put_iso _)]
  exact congrArg av (funext fun _ => (pile b).put_pad ..)

private theorem scatters [Nonempty (X A)] (sp : (pile b).Splits Seats A) : Scatters b x where
  decreases := sheltered_anti b
  contains := contained b
  projects := scatter_proj b x
  nested h := (scatter_proj b x _).sq_le (sheltered_anti b h (scatter_proj b x _).mem)
  convergence := by
    let y : X A := Classical.arbitrary _
    have hb : BddAbove (Set.range fun n => dist (throwAt b x 0) (scatter b x n) ^ 2) := by
      refine ⟨dist (throwAt b x 0) ((pile b).base Seats y) ^ 2, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact pow_le_pow_left₀ dist_nonneg ((scatter_proj b x n).dist_le (contained b n y)) _
    obtain ⟨hp, ht⟩ := project_decreasing (sheltered_anti b)
      (fun n => (closed_shelter b n).isComplete) (scatter_proj b x) hb
    let : ∀ d, Infinite (Seats d) := fun _ => inferInstanceAs (Infinite U)
    obtain ⟨u, hu⟩ := ((pile b).fixed_iff sp _).mp (stable b hp.mem)
    rw [← hu] at ht
    refine ⟨u, ht, fun ε hε => ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn t h
    rwa [← ((pile b).put_iso t).dist_eq, placed, ← (pile b).base_eq]
  deletion L D _ _ _ n e u := by
    have hd (i j) : dist (throwAt b x i) (throwAt b x j) ≤ 2 * dist x (u ⊠ b) := by
      rw [two_mul]
      exact (dist_triangle ..).trans_eq
        (congrArg₂ _ (dist_throw b x i u) ((dist_comm ..).trans (dist_throw b x j u)))
    have del := dist_av_delete (fun i => throwAt b x (e i).val) _ (fun _ _ => hd ..)
    rw [Nat.card_congr e, Nat.card_fin, Nat.cast_add, Nat.cast_one,
      av_equiv e (fun j => throwAt b x j.val)] at del
    exact del
  rename f n := by
    have i : Isometry (lob (A := A) b f) := (pile b).move_iso _
    simp only [scatter, isometry_av i, lob_throw]
  coverage n := Finite.exists_le (fun j : Fin (n+1) => seat j.val)
  formula := placed b x

end Shelters

theorem Scatter.of_prerequisites : Scatter where
  toTwoSwap := twoSwap_holds
  pool _ := {
    scatters b x := scatters b x
    dilution x b _ _ _ := dilution x b
    signed := signed
  }
  fixed := orbit_projects

end OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds
