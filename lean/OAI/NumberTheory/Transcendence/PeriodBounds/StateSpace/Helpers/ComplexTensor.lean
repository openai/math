module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address

/-!
# Complex tensor helpers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit]

namespace StateSpace

variable [TensorFacts] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι]

lemma isometry_creindex [Finite κ] (e : ι ≃ κ) : Isometry (creindex e : ComplexState A t ι → _) :=
  isometry_reindex _

lemma wMap_creindex [Finite κ] (e : ι ≃ κ) : WMap (creindex e : ComplexState A t ι → _) :=
  wMap_reindex _

lemma length_creindex [Finite κ]
    (e : ι ≃ κ) (x : ComplexState A t ι) : (x.creindex e).length = x.length :=
  length_reindex _ _

lemma close_creindex [Finite κ]
    {a : Bond} {S : ℝ} {x : ComplexState A t ι} (h : x.Close a S) (e : ι ≃ κ) :
    (x.creindex e).Close a S :=
  close_reindex h _

lemma localized_creindex [Finite κ] {x : ComplexState A t ι} (h : x.Localized) (e : ι ≃ κ) :
    (x.creindex e).Localized :=
  localized_reindex h _

lemma tails_creindex [Finite κ] {a : Bond} {s : Tail} {j : ℤ} {x : ComplexState A t ι}
    (h : x.Tails a s j) (e : ι ≃ κ) : (x.creindex e).Tails a s j :=
  tails_reindex h _

lemma sq_ctensor [Finite κ] (x x' : ComplexState A t ι) (y y' : ComplexState A t κ) :
    dist (x.ctensor y) (x'.ctensor y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [ctensor, ctensor, (isometry_reindex _).dist_eq, sq_tensor]

lemma wMap_ctensor [Finite κ] : WMap₂ (ctensor : ComplexState A t ι → ComplexState A t κ → _) := by
  refine ⟨(isometry_reindex _).continuous.comp wMap_tensor.continuous, ?_⟩
  intro u v w h
  let p := ContinuousMap.mk _ (wMap_tensor.continuous.comp (u.continuous.prodMk v.continuous))
  rw [ctensor, wMap_tensor.map u v p (fun _ => rfl)]
  exact (wMap_reindex _).map _ _ h

lemma chord_ctensor [Finite κ] (x x' : ComplexState A t ι) (y y' : ComplexState A t κ) (s : I) :
    chord (x.ctensor y) (x'.ctensor y') s = (chord x x' s).ctensor (chord y y' s) := by
  rw [ctensor, ctensor, ctensor, ← (isometry_reindex _).map_chord, chord_tensor]

lemma close_ctensor [Finite κ] {a b : Bond} {S : ℝ} {x : ComplexState A t ι} {y : ComplexState A t κ}
    (hx : x.Close a S) (hy : y.Close b S) : (x.ctensor y).Close (a + b) S :=
  close_reindex (close_tensor hx hy) _

lemma localized_ctensor [Finite κ]
    {x : ComplexState A t ι} {y : ComplexState A t κ} (hx : x.Localized) (hy : y.Localized) :
    (x.ctensor y).Localized :=
  localized_reindex (localized_tensor hx hy) _

lemma length_ctensor [Finite κ]
    {x : ComplexState A t ι} {y : ComplexState A t κ} (hx : x.Localized) (hy : y.Localized) :
    (x.ctensor y).length = x.length + y.length := by
  rw [ctensor, length_reindex, length_tensor hx hy]

lemma tails_ctensor [Finite κ]
    {a b : Bond} {s : Tail} {j : ℤ} {x : ComplexState A t ι} {y : ComplexState A t κ}
    (hx : x.Tails a s j) (hy : y.Tails b s j) : (x.ctensor y).Tails (a+b) s j :=
  tails_reindex (tails_tensor hx hy) _

lemma sq_cpile [Fintype κ] (x x' : κ → ComplexState A t ι) :
    dist (cpile x) (cpile x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  rw [cpile, cpile, (isometry_reindex _).dist_eq, sq_pile]

lemma continuous_cpile [Finite κ] : Continuous (cpile : (κ → ComplexState A t ι) → _) :=
  (isometry_reindex _).continuous.comp continuous_pile

lemma chord_cpile [Finite κ] (x x' : κ → ComplexState A t ι) (s : I) :
    chord (cpile x) (cpile x') s = cpile (fun i => chord (x i) (x' i) s) := by
  rw [cpile, cpile, cpile, ← (isometry_reindex _).map_chord, chord_pile]

lemma wCenter_cpile [Finite κ]
    (u : κ → C(Circle, ComplexState A t ι)) (w : C(Circle, ComplexState A t (κ × ι)))
    (h : ∀ z, w z = cpile (fun i => u i z)) :
    wCenter w = cpile (fun i => wCenter (u i)) := by
  let p := ContinuousMap.mk _ (continuous_pile.comp (continuous_pi (fun i => (u i).continuous)))
  rw [cpile, ← wCenter_pile _ p (fun _ => rfl)]
  symm
  apply (wMap_reindex _).map
  intro z
  exact (h z).symm

lemma close_cpile [Finite κ]
    {a : Bond} {S : ℝ} {x : κ → ComplexState A t ι} (h : ∀ i, (x i).Close a S) :
    (cpile x).Close (a.fan κ) S :=
  close_reindex (close_pile h) _

lemma localized_cpile [Finite κ] {x : κ → ComplexState A t ι} (h : ∀ i, (x i).Localized) :
    (cpile x).Localized :=
  localized_reindex (localized_pile h) _

lemma length_cpile [Fintype κ] {x : κ → ComplexState A t ι} (h : ∀ i, (x i).Localized) :
    (cpile x).length = ∑ i, (x i).length := by
  rw [cpile, length_reindex, length_pile h]

lemma tails_cpile [Finite κ] {a : Bond} {s : Tail} {j : ℤ} {x : κ → ComplexState A t ι}
    (h : ∀ i, (x i).Tails a s j) : (cpile x).Tails (a.fan κ) s j :=
  tails_reindex (tails_pile h) _

alias Close.ctensor := close_ctensor
alias Close.creindex := close_creindex
alias Localized.ctensor := localized_ctensor
alias Localized.creindex := localized_creindex
alias Tails.ctensor := tails_ctensor
alias Tails.creindex := tails_creindex

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
