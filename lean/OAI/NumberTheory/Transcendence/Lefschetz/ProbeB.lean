module

public import OAI.NumberTheory.Transcendence.Lefschetz.Stiff
public import OAI.NumberTheory.Transcendence.Lefschetz.HB

/-! # Probes for geometric families

Wrappers specializing `SpaceOver` and `Cell.evS` for cells of schemes.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Betti

variable {S : Scheme.{0}}
  {T T' T'' : Type} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace T'']

namespace AlgebraicGeometry.SFT

/-- Complex points of a scheme over a probe, i.e. after pulling back along
a continuous map. -/
abbrev anProbe (e : C(T, S.pt ℂ)) : SFT S ⥤ TopCat :=
  anOver S ⋙ SpaceOver.probe e

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell

variable (X : Cell (SFT S))

/-- Betti cohomology over a probe. -/
abbrev probeB (e : C(T, S.pt ℂ)) (A : Type) [AddCommGroup A] (i : ℤ) :=
  X.HS (SFT.anProbe e) A i

variable (R : Type) [Ring R] (i : ℤ)

/-- Evaluation from a probe to a fibre. -/
abbrev evB (e : C(T, S.pt ℂ)) (t : T) {s : S.pt ℂ} (h : e t = s) :
    X.probeB e R i →ₗ[R] X.HB s R i :=
  X.evS (SFT.anOver S) R i e t h

variable (e : C(T, S.pt ℂ)) (e' : C(T', S.pt ℂ)) (e'' : C(T'', S.pt ℂ))
    (f : C(T, T')) (hf : ∀ t, e' (f t) = e t)

/-- Restrict from a probe to a smaller one (or pull back along a probe map). -/
def resB (e : C(T, S.pt ℂ)) (e' : C(T', S.pt ℂ)) (f : C(T, T'))
    (hf : ∀ t, e' (f t) = e t) :
    X.probeB e' R i →ₗ[R] X.probeB e R i :=
  X.natS R i (Functor.whiskerLeft (SFT.anOver S) (SpaceOver.probeMap e e' f hf))

lemma evB_resB (t : T) {s : S.pt ℂ} (h : e t = s) (x) :
    X.evB R i e t h (X.resB R i e e' f hf x) =
      X.evB R i e' (f t) ((hf t).trans h) x :=
  X.evS_map _ _ _ e e' f hf t h x

@[simp] lemma resB_id : X.resB R i e e (.id T) (fun _ ↦ rfl) = LinearMap.id :=
  X.natS_id ..

lemma resB_trans (g : C(T', T'')) (hg : ∀ t, e'' (g t) = e' t) (x) :
    X.resB R i e e' f hf (X.resB R i e' e'' g hg x) =
      X.resB R i e e'' (g.comp f) (fun t ↦ (hg _).trans (hf t)) x := by
  rw [resB, resB, ← natS_comp_apply]; rfl

lemma resB_congr (g : C(T, T')) (hg : ∀ t, e' (g t) = e t) (hfg : ∀ t, f t = g t) :
    X.resB R i e e' f hf = X.resB R i e e' g hg := by
  cases ContinuousMap.ext hfg; rfl

lemma resB_bijective (h : IsHomeomorph f) :
    Function.Bijective (X.resB R i e e' f hf) := by
  let g : C(T', T) := ⟨_, (h.homeomorph f).symm.continuous⟩
  have hfg (t) : f (g t) = t := (h.homeomorph f).apply_symm_apply _
  have hgf (t) : g (f t) = t := (h.homeomorph f).symm_apply_apply _
  have hg (t) : e (g t) = e' t := by rw [← hf, hfg]
  refine Function.bijective_iff_has_inverse.mpr ⟨X.resB R i e' e g hg, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [resB_trans, X.resB_congr _ _ _ _ _ _ (.id _) (fun _ ↦ rfl) hfg, resB_id]; rfl
  · rw [resB_trans, X.resB_congr _ _ _ _ _ _ (.id _) (fun _ ↦ rfl) hgf, resB_id]; rfl

variable {X} {Y : Cell (SFT S)}

lemma pullS_evB (k : X ⟶ Y) (t : T) {s : S.pt ℂ} (h : e t = s) (x) :
    pullS _ R i k (Y.evB R i e t h x) =
      X.evB R i e t h (pullS _ R i k x) :=
  pullS_natS R i k _ x

lemma pullS_resB (k : X ⟶ Y) (x) :
    pullS _ R i k (Y.resB R i e e' f hf x) =
      X.resB R i e e' f hf (pullS _ R i k x) :=
  pullS_natS R i k _ x

variable (X) {R' : Type} [Ring R']

lemma postS_evB (a : R →+ R') (t : T) {s : S.pt ℂ} (h : e t = s) (x) :
    X.postS _ i a (X.evB R i e t h x) =
      X.evB R' i e t h (X.postS _ i a x) :=
  X.postS_natS i a _ x

lemma postS_resB (a : R →+ R') (x) :
    X.postS _ i a (X.resB R i e e' f hf x) =
      X.resB R' i e e' f hf (X.postS _ i a x) :=
  X.postS_natS i a _ x

end OAI.NumberTheory.Transcendence.Cell
