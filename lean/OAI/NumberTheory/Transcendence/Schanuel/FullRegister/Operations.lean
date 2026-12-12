module

public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Pairing
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Grading
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Products
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc

/-!
# Metric operations tracking pairs across layers

Pairs are preserved through geodesics, tensor operations and W disks;
continuous lifts pairing with macro families also exist. Everything
uses ordinary distance matching of sequences, with no length comparisons
across layers needed.
-/

@[expose] public noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth CAT Filter
open scoped unitInterval

variable [StateSpace.Facts] [Microstates.RepDistance] {ι α β : Type} [Finite α] [Finite β] {M : DigitScale ι}

namespace FullRegister
namespace Pairs

variable {x x' : FullRegister M α} {y : FullRegister M β} {u u' : M.Micro α} {v : M.Micro β}

theorem geo (hx : Pairs x u) (hx' : Pairs x' u') (t : I) :
    Pairs (x.geo x' t) (fun i => chord (u i) (u' i) t) := by
  rw [pairs_iff (x.represents.geo x'.represents t)]
  refine ((hx.negligible.const_mul (1 - (t : ℝ))).add (hx'.negligible.const_mul t)).bound_dist
    (.of_forall fun i => ?_)
  rw [Microstates.Pad.val_chord, StateFamily.geo, (M.isometry_inset i).map_chord]
  exact dist_chord_le ..

theorem reindex (hx : Pairs x u) (e : α ≃ β) :
    Pairs (Register.reindex e x) (fun i => (M.microstates i).reindex e (u i)) := by
  have hs : StateFamily.Represents (fun i => StateSpace.busReindex e (x.rep i)) (Register.reindex e x) :=
    x.represents.run fun _ => ComplexDigits.reindex _ e
  rw [pairs_iff hs]
  apply Scale.Negligible.symm
  exact hx.negligible.symm.congr (.of_forall fun i =>
    ((M.microstates i).dist_embed_reindex e (x.rep i) (u i)).symm)

omit [Microstates.RepDistance] in
private theorem pair_represents (x : FullRegister M α) (y : FullRegister M β) :
    StateFamily.Represents (fun i => StateSpace.busTensor (x.rep i) (y.rep i)) (Register.pair x y) :=
  (x.represents.pack y.represents).run fun _ => (ComplexDigits.binary ..).symm

theorem pair (hx : Pairs x u) (hy : Pairs y v) :
    Pairs (Register.pair x y) (fun i => (M.microstates i).tensor (u i) (v i)) := by
  rw [pairs_iff (pair_represents ..)]
  apply Scale.Negligible.symm
  exact Scale.negligible_sq_add hx.negligible.symm hy.negligible.symm
    (.of_forall fun _ => (Microstates.sq_embed_tensor ..).le)

theorem lineup {x : α → FullRegister M Unit} {u : α → M.Micro Unit}
    (hx : ∀ a, Pairs (x a) (u a)) :
    Pairs (Register.lineup x) (fun i => (M.microstates i).tensorScalars fun a => u a i) := by
  let := Fintype.ofFinite α
  have hs : StateFamily.Represents (fun i => StateSpace.digitTensorScalars fun a => (x a).rep i) (Register.lineup x) :=
    (StateFamily.Represents.packPi (fun a => (x a).represents)).run fun _ => (ComplexDigits.singles ..).symm
  rw [pairs_iff hs]
  exact (Scale.negligible_of_sum_sq _ (fun a => (hx a).negligible.symm)
    (.of_forall fun _ => (Microstates.sq_embed_tensorScalars ..).le)).symm

theorem deck {J : α → Type} [∀ a, Finite (J a)]
    {x : ∀ a, FullRegister M (J a)} {u : ∀ a, M.Micro (J a)}
    (hx : ∀ a, Pairs (x a) (u a)) :
    Pairs (Register.deck x) (fun i => (M.microstates i).tensorFamily fun a => u a i) := by
  let := Fintype.ofFinite α
  have hs : StateFamily.Represents (fun i => StateSpace.digitTensorFamily fun a => (x a).rep i) (Register.deck x) :=
    (StateFamily.Represents.packPi (fun a => (x a).represents)).run fun _ => (ComplexDigits.sigma ..).symm
  rw [pairs_iff hs]
  exact (Scale.negligible_of_sum_sq _ (fun a => (hx a).negligible.symm)
    (.of_forall fun _ => (Microstates.sq_embed_tensorFamily ..).le)).symm

/-- Recover pairings by popping a micro sequence paired with a macro product. -/
theorem splitGrade_pair {p : M.Micro (α ⊕ β)} (h : Pairs (Register.pair x y) p) :
    Pairs x (fun i => ((M.microstates i).splitGrade (p i)).1) ∧
    Pairs y (fun i => ((M.microstates i).splitGrade (p i)).2) := by
  have ht := (h.tracks (pair_represents ..)).symm
  constructor
  · unfold Pairs
    apply Scale.Negligible.symm
    refine ht.bound_dist (.of_forall fun i => ?_)
    have le := (M.microstates i).dist_embed_leftGrade (StateSpace.busTensor (x.rep i) (y.rep i)) (p i)
    erw [StateSpace.busQ_tensor] at le
    exact le
  · unfold Pairs
    apply Scale.Negligible.symm
    refine ht.bound_dist (.of_forall fun i => ?_)
    have le := (M.microstates i).dist_embed_rightGrade (StateSpace.busTensor (x.rep i) (y.rep i)) (p i)
    erw [StateSpace.busK_tensor] at le
    exact le

end Pairs

/-! ## Tracking disks and other continuous data -/

open Metric

theorem exists_pairs_clouded [Microstates.Ready] {K : Type*} [TopologicalSpace K]
    {x : (ι → K) → FullRegister M α} (h : HasContinuousRep x) :
    ∃ u : ∀ i, C(K, (M.microstates i).Pad α), ∀ z, Pairs (x z) (fun i => u i (z i)) := by
  obtain ⟨p, hp, hc, hs⟩ := h
  exact ⟨fun i => ⟨_, (M.continuous_land i).comp (hp i)⟩,
    fun z => pairs_land (hs z) (.of_forall fun i => hc i _)⟩

theorem pairs_disc {x : (ι → ClosedUnitDisc) → FullRegister M α} (h : Disc x)
    {u : ∀ i : ι, ℂ → (M.microstates i).Pad α} (hu : ∀ i, WHolo (u i) (closedBall 0 1))
    (hr : ∀ ζ : ι → Circle, Pairs (x (rim ζ)) (fun i => u i (ζ i))) (z : ι → ClosedUnitDisc) :
    Pairs (x z) (fun i => u i (z i)) := by
  obtain ⟨p, hp, -, hs⟩ := h
  let v (i : ι) (w : ℂ) := √(M.weight i) * dist (u i w).val (M.inset i (p i w))
  let err (w : ι → ClosedUnitDisc) := trim M.U fun i => v i (w i)
  have he (w) : Pairs (x w) (fun i => u i (w i)) ↔ err w = 0 := by
    rw [pairs_iff (hs w), Scale.negligible_iff]
    exact trim_eq_zero_iff.symm
  have hsh : SubharmonicProfile err := by
    refine ⟨v, fun i => ?_, fun _ => rfl⟩
    exact (((hu i).map Microstates.Pad.wMap_val).psh_dist ((hp i).map (M.wMap_inset i))).nonneg_mul
      (Real.sqrt_nonneg _)
  refine (he z).mpr (le_antisymm
    (hsh.le_of_rim (fun ζ => ((he _).mp (hr ζ)).le) z) ?_)
  exact trim_nonneg (.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)

theorem pairs_fill {x : (ι → ClosedUnitDisc) → FullRegister M α} (h : Disc x)
    (u : ∀ i : ι, C(Circle, (M.microstates i).Pad α))
    (hr : ∀ ζ : ι → Circle, Pairs (x (rim ζ)) (fun i => u i (ζ i))) (z : ι → ClosedUnitDisc) :
    Pairs (x z) (fun i => fill (u i) (z i)) := by
  apply pairs_disc h (fun i => wholo_fill _)
  intro ζ
  simpa only [fill_circle] using hr ζ

theorem pairs_wCenter {x : (ι → ClosedUnitDisc) → FullRegister M α} (h : Disc x)
    (u : ∀ i : ι, C(Circle, (M.microstates i).Pad α))
    (hr : ∀ ζ : ι → Circle, Pairs (x (rim ζ)) (fun i => u i (ζ i))) :
    Pairs (x 0) (fun i => wCenter (u i)) := by
  simp_rw [← fill_zero]
  exact pairs_fill h u hr 0

theorem exists_pairs_disc [Microstates.Ready] {x : (ι → ClosedUnitDisc) → FullRegister M α} (h : Disc x) :
    ∃ u : ∀ i : ι, ℂ → (M.microstates i).Pad α, (∀ i, WHolo (u i) (closedBall 0 1)) ∧
      ∀ z : ι → ClosedUnitDisc, Pairs (x z) (fun i => u i (z i)) := by
  obtain ⟨u, hu⟩ := exists_pairs_clouded h.hasContinuousRep.on_rim
  exact ⟨_, fun _ => wholo_fill _, pairs_fill h u hu⟩

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
