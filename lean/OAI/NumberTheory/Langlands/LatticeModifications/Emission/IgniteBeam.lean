module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Launch

/-!
# Emitting through a common beam
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {ι : Type} {L : Lab ι} {m : Seal.Mode}
variable {x : Lot K I} {y : Lot K J}
variable {A : Screen x e L} {B : Screen y e L}

/-- Density of the keys. -/
structure Screen.Dense (A : Screen x e L) (m : Seal.Mode) : Prop where
  ready : A.scene.Ready
  restrict : ∃ u : (A.mini.sec m).C ⟶ (A.sec m).C,
    A.mini.At m (A.sec m).P.price (A.key m) 1 u ∧ IsIso u

lemma Screen.Dense.detects [SealLaw] (h : A.Dense m) : A.Detects m :=
  let ⟨_,a,i⟩ := h.restrict
  Screen.detects h.ready a i

namespace Projector

variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

lemma Emits.uniq {r r'} {F F'} (dense : A.Detects m)
    (cp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete ((B.sec m).P.price z))
    (a : P.Emits m A B r F) (b : P.Emits m A B r' F') : F = F' :=
  dense.unique cp a.shows b.shows
    (Signal.Carry.compare (a.admits.full e) a.carries.some b.carries.some)

lemma Emits.emit {r F} (dense : A.Detects m)
    (cp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete ((B.sec m).P.price z))
    (a : P.Emits m A B r F) :
    P.Emits m A B r (P.emit m A B) :=
  let ⟨_,h⟩ : ∃ r, P.Emits m A B r (P.emit m A B) :=
    Classical.epsilon_spec (p := fun F => ∃ r, P.Emits m A B r F) ⟨_,_,a⟩
  (show F = P.emit m A B from Emits.uniq dense cp a h) ▸ a

open Probe

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}

lemma ignite_beam [PricingAPI] [PrismLaw] [SealLaw]
    {M : Metal}
    {R : Roll (x.core.seeds e) (Line ℚ d) M.C.Obj}
    {S : Roll (y.core.seeds e) (Line ℚ d) M.C.Obj}
    (dense : A.Dense m)
    (cp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete ((B.sec m).P.price z))
    (ad : P.Admits)
    (cover : s.Covers L) (good : M.Good)
    (pr : (M.portrait d).Positive R) (ps : (M.portrait d).Positive S)
    {r t : ℝ}
    (src : ProbeBeam L s R (A.sec m).P.price (A.key m) (r * t))
    (tgt : ProbeBeam L s S (B.sec m).P.price (B.key m) t)
    (w : (ad.signal e).Yoke R S) :
    P.Emits m A B r (P.emit m A B) := by
  obtain ⟨u,a,iso⟩ := dense.restrict
  have src' := src.comp a.shows a.gen
  rw [one_mul] at src'
  obtain ⟨G,g,⟨c⟩⟩ := Signal.launch (A := A.mini) (ad.full e) good cover pr ps
    dense.ready src' cp tgt w
  let F := inv u ≫ G
  have f : A.scene.Runs m (B.sec m).P.price r F := by
    intro z hz
    have h := (a.shows hz).inv.trans (g hz)
    rw [inv_one,one_mul] at h
    exact h
  apply Emits.emit dense.detects cp
  refine ⟨f,ad,⟨c.left ?_⟩⟩
  have p := a.post f
  have h : u ≫ F = G := IsIso.hom_inv_id_assoc ..
  rw [h] at p
  exact p.gen.some.symm

end Projector
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
