module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.LimitActions
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Replica actions

ReplicaSwap n exchanges a replica bit with the external copy bit, on a register doubled.
Turn n flips that replica bit on the first factor, on a product register.
This file spells out the abstract compatibility requirements on such actions, with
a view to implementing exactly two consequences:
* Turning one bit preserves the condition that folding bits going to infinity
  approximately fix the tensor square.
* On such states, approximate invariance under turns in the tail detects exact
  invariance of the tensor square under swapping a factor.

All requirements are made on the broadcast registry, then lifted to the
ancient registry (Raw wires).
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT Raw Filter

/-- Swap the first components of the two copies. -/
def switch (X Y : Type) : (X ◇ Y) ◇ X ◇ Y ⇝ (X ◇ Y) ◇ X ◇ Y where
  toFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor product of paired states. -/
def join {X Y Z W : Type} {S : Type → Type*} [Wires S] (x : S (X × Y)) (z : S (Z × W)) :
    S ((X × Z) × (Y × W)) :=
  run (Equiv.prodProdProdComm ..) (x ⊠ z)

structure ReplicaSwap (B : Broadcast) where
  /-- ReplicaSwap replica. -/
  fan {X : Type} (n : ℕ) : B.IsometricAction (X × X)
  /-- Flip first factor at replica. -/
  turn {X Y : Type} (n : ℕ) : B.IsometricAction (X × Y)
  fan_run {X Y : Type} (e : X ⇝ Y) (x : B (X × X)) (n : ℕ) :
    (fan n).push (run (e ⨷ e) x) = run (e ⨷ e) ((fan n).push x)
  fan_join {X Y : Type} (x : B (X × X)) (y : B (Y × Y)) (n : ℕ) :
    (fan n).push (join x y) = join ((fan n).push x) ((fan n).push y)
  turn_join {X Y Z W : Type} (x : B (X × Y)) (z : B (Z × W)) (n : ℕ) :
    (turn n).push (join x z) = join ((turn n).push x) ((turn n).push z)
  switch_fan {X Y : Type} (x : B (X × Y)) (n : ℕ) :
    run (switch X Y) ((fan n).push (x ⊠ x)) =
      (fan n).push ((turn n).push x ⊠ (turn n).push x)
  /-- Turning at another bit preserves the fan defect. -/
  fan_turn {X Y : Type} (x : B (X × Y)) {m n : ℕ} (h : m ≠ n) :
    dist ((fan n).push ((turn m).push x ⊠ (turn m).push x))
        ((turn m).push x ⊠ (turn m).push x) =
      dist ((fan n).push (x ⊠ x)) (x ⊠ x)

namespace ReplicaSwap

variable {B : Broadcast} (D : B.ReplicaSwap) {X Y Z W : Type}

theorem press_run (e : X ⇝ Y) (x : B.Raw (X × X)) (n : ℕ) :
    (D.fan n).press (run (e ⨷ e) x) = run (e ⨷ e) ((D.fan n).press x) :=
  ((x.lim_rep.run _).press _).eq ((x.lim_rep.press _).run _) (fun _ => D.fan_run ..)

theorem press_join (x : B.Raw (X × X)) (y : B.Raw (Y × Y)) (n : ℕ) :
    (D.fan n).press (join x y) = join ((D.fan n).press x) ((D.fan n).press y) :=
  (((x.lim_rep.pack y.lim_rep).run _).press _).eq
    (((x.lim_rep.press _).pack (y.lim_rep.press _)).run _)
    (fun _ => D.fan_join ..)

theorem turn_press_join (x : B.Raw (X × Y)) (z : B.Raw (Z × W)) (n : ℕ) :
    (D.turn n).press (join x z) = join ((D.turn n).press x) ((D.turn n).press z) :=
  (((x.lim_rep.pack z.lim_rep).run _).press _).eq
    (((x.lim_rep.press _).pack (z.lim_rep.press _)).run _)
    (fun _ => D.turn_join ..)

theorem switch_press (x : B.Raw (X × Y)) (n : ℕ) :
    run (switch X Y) ((D.fan n).press (x ⊠ x)) =
      (D.fan n).press ((D.turn n).press x ⊠ (D.turn n).press x) :=
  (((x.lim_rep.pack x.lim_rep).press _).run _).eq
    (((x.lim_rep.press _).pack (x.lim_rep.press _)).press _)
    (fun _ => D.switch_fan ..)

theorem press_turn (x : B.Raw (X × Y)) {m n : ℕ} (h : m ≠ n) :
    dist ((D.fan n).press ((D.turn m).press x ⊠ (D.turn m).press x))
        ((D.turn m).press x ⊠ (D.turn m).press x) =
      dist ((D.fan n).press (x ⊠ x)) (x ⊠ x) := by
  have h₁ := x.lim_rep.pack x.lim_rep
  have h₂ := (x.lim_rep.press (D.turn m)).pack (x.lim_rep.press (D.turn m))
  exact tendsto_nhds_unique
    (((h₂.press (D.fan n)).dist h₂).congr fun _ => D.fan_turn _ h)
    ((h₁.press (D.fan n)).dist h₁)

/-! ## Replica condition -/

open Topology

/-- Stability under folding the replica bits far out. -/
def Stable (x : B.Raw X) : Prop :=
  Tendsto (fun n => (D.fan n).press (x ⊠ x)) atTop (𝓝 (x ⊠ x))

theorem stable_axis (X : Type) [Alphabet X] (t : ℝ) : D.Stable (axis B X t) := by
  rw [Stable, ← Line.pack_apply, ← axis_prod]
  exact tendsto_const_nhds.congr fun n => ((D.fan n).fixed_axis t).symm

variable {D}

theorem Stable.act (e : X ⇝ Y) {x : B.Raw X} (hx : D.Stable x) :
    D.Stable (run e x) := by
  rw [Stable, ← run_par e e]
  exact (((continuous_run (X := B.Raw) (e ⨷ e)).tendsto _).comp hx).congr
    (fun _ => (D.press_run ..).symm)

theorem Stable.turn {x : B.Raw (X × Y)} (hx : D.Stable x) (m : ℕ) :
    D.Stable ((D.turn m).press x) := by
  rw [Stable, tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop m] with n hn
  exact (D.press_turn x hn.ne).symm

section Pairing

variable {R : Type*} [GateSystem R] {S : R → Type*}
  [Wires S]

private theorem run_weave {A B C D : R} (a : S A) (b : S B) (c : S C) (d : S D) :
    run weaveG ((a ⊠ b) ⊠ (c ⊠ d)) = (a ⊠ c) ⊠ (b ⊠ d) := by
  simp only [weaveG, wakeG, run_seq, run_assoc, run_inv_assoc, run_par, run_id, run_swap]

private theorem run_cross {A B : R} (a : S A) (b : S B) :
    run crossG ((a ⊠ b) ⊠ (a ⊠ b)) = (a ⊠ b) ⊠ (a ⊠ b) := by
  rw [crossG, run_seq, run_par, run_swap, run_id, run_seq, run_weave, run_par, run_swap, run_id]

variable [∀ X, MetricSpace (S X)] [IsometricGates S] [Nice S]

theorem pair_embed (A B : R) : IsEmbedding (fun p : S A × S B => p.1 ⊠ p.2) := by
  refine AntilipschitzWith.isEmbedding (K := 1) ?_ continuous_pack
  refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
  rw [Prod.dist_eq, NNReal.coe_one, one_mul]
  refine max_le ?_ ?_
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem pair_tendsto {A B : R} {ι : Type*} {f : ι → S A} {g : ι → S B} {l : Filter ι}
    {a : S A} {b : S B} :
    Tendsto (fun i => f i ⊠ g i) l (𝓝 (a ⊠ b)) ↔
      Tendsto f l (𝓝 a) ∧ Tendsto g l (𝓝 b) := by
  change Tendsto ((fun p : S A × S B => p.1 ⊠ p.2) ∘ fun i => (f i, g i)) l
    (𝓝 ((a, b).1 ⊠ (a, b).2)) ↔ _
  rw [← (pair_embed A B).tendsto_nhds_iff]
  exact ⟨fun h => ⟨h.fst_nhds, h.snd_nhds⟩, fun h => h.1.prodMk_nhds h.2⟩

end Pairing

theorem join_pack {S : Type → Type*} [Wires S] (x : S X) (y : S Y) (z : S Z) (w : S W) :
    join (x ⊠ y) (z ⊠ w) = (x ⊠ z) ⊠ (y ⊠ w) := run_weave x y z w

variable (D)

theorem stable_pack (x : B.Raw X) (y : B.Raw Y) :
    D.Stable (x ⊠ y) ↔ D.Stable x ∧ D.Stable y := by
  rw [Stable, ← join_pack]
  simp only [press_join]
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [join, dist_run]
  rw [← tendsto_iff_dist_tendsto_zero, pair_tendsto]
  rfl

/-! ## Closure -/

theorem fan_equi : Equicontinuous (fun n => (D.fan (X := X) n).press) :=
  (LipschitzWith.uniformEquicontinuous _ 1
    (fun n => (D.fan n).isometry_press.lipschitzWith)).equicontinuous

theorem stable_closed : IsClosed {x : B.Raw X | D.Stable x} :=
  ((D.fan_equi (X := X)).isClosed_setOfPred_tendsto (l := atTop) continuous_id).preimage
    ((continuous_pack (X := B.Raw) (A := X) (B := X)).comp (continuous_id.prodMk continuous_id))

theorem stable_geo : Geoconvex {x : B.Raw X | D.Stable x} := by
  simp only [Geoconvex, Set.mem_ofPred_eq, Stable]
  intro x hx y hy t
  rw [← chord_pack]
  exact (CAT.tendsto_chord hx hy tendsto_const_nhds).congr
    (fun n => ((D.fan n).isometry_press.map_chord _ _ _).symm)

private theorem wet_fixed {ι : Type*} {l : Filter ι} {S : Type*} [MetricSpace S] [WSpace S]
    {f : ι → S → S} (hw : ∀ i, WMap (f i)) (hc : Equicontinuous f) :
    WClosed {x : S | Tendsto (fun i => f i x) l (𝓝 x)} := by
  intro u hu
  let v (i : ι) : C(Circle, S) := ⟨_, (hw i).continuous.comp u.continuous⟩
  have hv : Equicontinuous (fun i z => v i z) := fun z U h =>
    (u.continuous.tendsto z).eventually (hc (u z) U h)
  have ht : Tendsto v l (𝓝 u) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (UniformFun.tendsto_iff_tendstoUniformly.mp ((hv.tendsto_uniformFun_iff_pi l u).mpr
        (tendsto_pi_nhds.mpr hu)))
  exact ((continuous_wCenter.tendsto u).comp ht).congr
    (fun i => ((hw i).map u (v i) (fun _ => rfl)).symm)

theorem stable_wet : WClosed {x : B.Raw X | D.Stable x} := by
  intro u hu
  let v : C(Circle, B.Raw (X × X)) := ⟨_, continuous_pack.comp
    (u.continuous.prodMk u.continuous)⟩
  change D.Stable (wCenter u)
  rw [Stable, PreservesInterpolation.wMap_pack.map u u v (fun _ => rfl)]
  exact wet_fixed (l := atTop) (fun n => (D.fan n).wet_press) D.fan_equi v hu

/-! ## Splitting detector -/

theorem switch_iff (x : B.Raw (X × Y)) :
    run (switch X Y) (x ⊠ x) = x ⊠ x ↔ ∃ a : B.Raw X, ∃ b : B.Raw Y, x = a ⊠ b := by
  have hc : switch X Y = swapG ⨟ crossG := rfl
  rw [hc, run_seq, run_swap]
  let := x.alphabet
  let : Alphabet X := Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
  let : Alphabet Y := Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_left ..)
  refine ⟨Saturated.split_of_cross (X := B.Raw) (A := X) (B := Y) x, ?_⟩
  rintro ⟨a, b, rfl⟩
  exact run_cross a b

variable {D}

/-- On replica-stable states, convergence to turn invariance detects products. -/
theorem Stable.detect {x : B.Raw (X × Y)} (hx : D.Stable x) :
    Tendsto (fun n => (D.turn n).press x) atTop (𝓝 x) ↔
      ∃ a : B.Raw X, ∃ b : B.Raw Y, x = a ⊠ b := by
  let y n := (D.turn n).press x
  have h : Tendsto (fun n => dist (y n ⊠ y n) (x ⊠ x)) atTop
      (𝓝 (dist (run (switch X Y) (x ⊠ x)) (x ⊠ x))) := by
    unfold Stable at hx
    refine (((continuous_run (X := B.Raw) (switch X Y)).tendsto _ |>.comp hx).dist hx).congr
      fun n => ?_
    rw [Function.comp_apply, switch_press, (D.fan n).isometry_press.dist_eq]
  rw [← switch_iff, ← dist_eq_zero]
  have hp : Tendsto (fun n => y n ⊠ y n) atTop (𝓝 (x ⊠ x)) ↔ Tendsto y atTop (𝓝 x) :=
    pair_tendsto.trans ⟨And.left, fun h => ⟨h, h⟩⟩
  rw [← hp, tendsto_iff_dist_tendsto_zero]
  exact ⟨tendsto_nhds_unique h, fun e => e ▸ h⟩

end ReplicaSwap
end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
