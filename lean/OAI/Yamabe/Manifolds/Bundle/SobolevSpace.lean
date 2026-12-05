module

public import OAI.Yamabe.Sobolev.HilbertPredicates
public import OAI.Yamabe.Manifolds.Bundle.MixedSections

namespace OAI

/-!
Global Sobolev spaces at high integer regularity, definitions.
-/

public noncomputable section

namespace Yamabe.Manifolds.Bundle

open Yamabe.Sobolev
variable {X E : Type} [TopologicalSpace X] [Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sobolev predicate. Agrees with the local Sobolev predicate in
our range (high order, valid bundle, compact base); see
`Bundle.sob_iff`. A fallback makes the predicate define a Hilbert space
even in unsupported cases. -/
def SobolevSection (V : VectorBundle X E) (m : ℕ) : (X → E) → Prop :=
  fallbackRK fun f => ∀ x, V.MixedSection ⊤ m (fun (_ : ℝ) => f) 0 x

instance (V : VectorBundle X E) (m : ℕ) : HasHilbertTopology (V.SobolevSection m) := by
  unfold SobolevSection
  infer_instance

/-- Sobolev space with a noncanonical Hilbert norm and continuous evaluation.
Subtype-like: `u.val : X → E`, `u.property : V.SobolevSection m u`.
Linear operations pointwise by definition. -/
abbrev SobolevSections (V : VectorBundle X E) (m : ℕ) := HilbertSections (V.SobolevSection m)

/-- Pack a section; zero if the predicate fails. -/
def toSobolev (V : VectorBundle X E) (m : ℕ) (f : X → E) : V.SobolevSections m := by
  classical
  exact if h : V.SobolevSection m f then ⟨f,h⟩ else 0

variable {V : VectorBundle X E} {m : ℕ} {f : X → E}

theorem sob_def (V : VectorBundle X E) (m : ℕ) :
    V.SobolevSection m = fallbackRK (fun f => ∀ x, V.MixedSection ⊤ m (fun (_ : ℝ) => f) 0 x) := by rfl

theorem val_toSobolev (hf : V.SobolevSection m f) : (V.toSobolev m f).val = f := by
  classical
  simp [toSobolev, hf]

@[simp] theorem toSobolev_val (u : V.SobolevSections m) : V.toSobolev m u.val = u :=
  HilbertSections.val_injective (val_toSobolev u.property)

theorem sob_iff_val_toSobolev : V.SobolevSection m f ↔ (V.toSobolev m f).val = f :=
  ⟨val_toSobolev, fun h => h ▸ (V.toSobolev m f).property⟩

/-- Lowering map (or zero if undefined). -/
def lower (V : VectorBundle X E) (m n : ℕ) : V.SobolevSections m →L[ℝ] V.SobolevSections n := by
  classical
  exact if h : ∀ f, V.SobolevSection m f → V.SobolevSection n f then HilbertSections.inclusion h else 0

theorem lower_spec {n : ℕ} (h : ∀ f, V.SobolevSection m f → V.SobolevSection n f)
    (u : V.SobolevSections m) :
    (V.lower m n u).val = u.val := by
  rw [lower, dite_eq_left h]
  rfl

variable {Y : Type} [TopologicalSpace Y] [Space Y]

/-- Pullback (or zero if undefined). -/
def pullSobolev (V : VectorBundle X E) (f : Y → X) (m : ℕ) :
    V.SobolevSections m →L[ℝ] (V.pull f).SobolevSections m := by
  classical
  exact if h : ∀ u : V.SobolevSections m, (V.pull f).SobolevSection m (fun y => u (f y)) then
    HilbertSections.lift (fun y => HilbertSections.eval (f y)) h
  else 0

theorem pullSobolev_spec {f : Y → X}
    (h : ∀ u : V.SobolevSections m, (V.pull f).SobolevSection m (fun y => u (f y)))
    (u : V.SobolevSections m) (y : Y) :
    V.pullSobolev f m u y = u (f y) := by
  rw [pullSobolev, dite_eq_left h]
  rfl

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def sobolevSumEquivOf {W : VectorBundle X F}
    (h : ∀ f, (V.sum W).SobolevSection m f ↔ V.SobolevSection m (fun x => (f x).1) ∧ W.SobolevSection m (fun x => (f x).2)) :
    (V.SobolevSections m × W.SobolevSections m) ≃L[ℝ] (V.sum W).SobolevSections m :=
  let pair : V.SobolevSections m × W.SobolevSections m →L[ℝ] (V.sum W).SobolevSections m :=
    HilbertSections.lift
      (fun x => (HilbertSections.eval x).prodMap (HilbertSections.eval x))
      (fun u => (h _).mpr ⟨u.1.property, u.2.property⟩)
  let fst : (V.sum W).SobolevSections m →L[ℝ] V.SobolevSections m :=
    HilbertSections.lift (fun x => (ContinuousLinearMap.fst ℝ E F).comp (HilbertSections.eval x))
      (fun u => ((h _).mp u.property).1)
  let snd : (V.sum W).SobolevSections m →L[ℝ] W.SobolevSections m :=
    HilbertSections.lift (fun x => (ContinuousLinearMap.snd ℝ E F).comp (HilbertSections.eval x))
      (fun u => ((h _).mp u.property).2)
  { pair with
    invFun := fst.prod snd
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := pair.continuous
    continuous_invFun := (fst.prod snd).continuous }

/-- Map on Sobolev spaces induced by a section of Hom (or zero if undefined). -/
def mapSobolev (V : VectorBundle X E) (W : VectorBundle X F) (m : ℕ) (g : X → E →L[ℝ] F) :
    V.SobolevSections m →L[ℝ] W.SobolevSections m := by
  classical
  exact if h : ∀ u : V.SobolevSections m, W.SobolevSection m (fun x => g x (u x)) then
    HilbertSections.lift (fun x => (g x).comp (HilbertSections.eval x)) h
  else 0

theorem mapSobolev_spec {W : VectorBundle X F} {g : X → E →L[ℝ] F}
    (h : ∀ u : V.SobolevSections m, W.SobolevSection m (fun x => g x (u x))) (u : V.SobolevSections m) (x : X) :
    V.mapSobolev W m g u x = g x (u x) := by
  rw [mapSobolev, dite_eq_left h]
  rfl

/-- Pair, totalized. -/
def sumSobolev (V : VectorBundle X E) (W : VectorBundle X F) (m : ℕ) :
    V.SobolevSections m × W.SobolevSections m →L[ℝ] (V.sum W).SobolevSections m := by
  classical
  exact if h : ∀ f, (V.sum W).SobolevSection m f ↔ V.SobolevSection m (fun x => (f x).1) ∧ W.SobolevSection m (fun x => (f x).2) then
    (sobolevSumEquivOf h).toContinuousLinearMap
  else 0

theorem sumSobolev_eq {W : VectorBundle X F}
    (h : ∀ f, (V.sum W).SobolevSection m f ↔ V.SobolevSection m (fun x => (f x).1) ∧ W.SobolevSection m (fun x => (f x).2)) :
    V.sumSobolev W m = (sobolevSumEquivOf h).toContinuousLinearMap := by
  rw [sumSobolev, dite_eq_left h]

/-- Split, totalized. -/
def splitSobolev (V : VectorBundle X E) (W : VectorBundle X F) (m : ℕ) :
    (V.sum W).SobolevSections m →L[ℝ] V.SobolevSections m × W.SobolevSections m := by
  classical
  exact if h : ∀ f, (V.sum W).SobolevSection m f ↔ V.SobolevSection m (fun x => (f x).1) ∧ W.SobolevSection m (fun x => (f x).2) then
    (sobolevSumEquivOf h).symm.toContinuousLinearMap
  else 0

theorem splitSobolev_eq {W : VectorBundle X F}
    (h : ∀ f, (V.sum W).SobolevSection m f ↔ V.SobolevSection m (fun x => (f x).1) ∧ W.SobolevSection m (fun x => (f x).2)) :
    V.splitSobolev W m = (sobolevSumEquivOf h).symm.toContinuousLinearMap := by
  rw [splitSobolev, dite_eq_left h]

end Yamabe.Manifolds.Bundle

end

end OAI
