module

public import OAI.Yamabe.Boundary.PoissonRate
public import OAI.Yamabe.Boundary.TransmissionFlat
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Sobolev.Domain
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Boundary.PoissonInsert

namespace OAI

/-!
Approximate Poisson extension with compact error, via separated
decaying exponentials cut off in the collar.
-/

public section
namespace Yamabe.Boundary.Poisson

open Sobolev Manifolds Transmission

local notation "T" => UnitAddTorus (Fin 3)
variable
  {X : Type} [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {t : Tube X T} {V : FramedVectorBundle X T E} {W : FramedVectorBundle X T F}
  {m : ℕ} [HighOrder m]
  {σ : Fin 4 → E →L[ℝ] F}
  {r : ℝ}

/-- Approximate Poisson extension on the stable branch (first order). -/
theorem poisson_one
    (ht : t.Regular) (hs : t.side ≠ .both)
    (hr : r = if t.side = .neg then 1 else -1)
    (hV : V.Compatible t) (hW : W.Compatible t)
    {D : V.bundle.SobolevSections (m+1) →L[ℝ] W.bundle.SobolevSections m}
    (hD : Flat σ t V W D)
    {b : Fin 3 → E →L[ℝ] E} (hb : ∀ i v, σ 0 (b i v) = σ i.succ v)
    {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
    (a : I →L[ℝ] Trace (m+1) E)
    (ha : IsCompactOperator ((r • ContinuousLinearMap.id ℝ _ + bhat b (m+1)).comp a)) :
    ∃ P : Trace (m+1) E →L[ℝ] V.bundle.SobolevSections (m+1),
      (∀ y, V.boundaryTrace t (m+1) (P y) = y) ∧
      IsCompactOperator ((D.comp P).comp a) := by
  obtain ⟨δ, hδ, hf⟩ := hD.formula
  obtain ⟨c, hd⟩ := exists_setup hs hr hδ
  obtain ⟨κ, hk, he⟩ := c.exists_good
  refine ⟨c.op κ V (m+1), c.trace_op hk ht hV he, ?_⟩
  have h := c.compact_error hk ht hV hW hD
    (fun u z hz h => hf u z hz (h.trans_lt hd))
  have hs' := compact_sym σ r m b hb a ha
  exact compact_pre_mod h a (hs'.clm_comp (c.op κ W m))

/-- Approximate Poisson extension for a Laplace-type composition. -/
theorem poisson_two
    (ht : t.Regular) (hs : t.side ≠ .both)
    (hr : r = if t.side = .neg then 1 else -1)
    (hV : V.Compatible t) (hW : W.Compatible t)
    {D : V.bundle.SobolevSections (m+2) →L[ℝ] W.bundle.SobolevSections (m+1)}
    (hD : Flat σ t V W D)
    {τ : Fin 4 → F →L[ℝ] E}
    {D' : W.bundle.SobolevSections (m+1) →L[ℝ] V.bundle.SobolevSections m}
    (hD' : Flat τ t W V D')
    (hC : CliffordRelation σ τ) :
    ∃ P : Trace (m+2) E →L[ℝ] V.bundle.SobolevSections (m+2),
      (∀ y, V.boundaryTrace t (m+2) (P y) = y) ∧
      (∀ y, V.normalJet t (m+2) 1 (P y) = r • muDrop (m+1) y) ∧
      IsCompactOperator ((D'.comp D).comp P) := by
  obtain ⟨δ, hδ, hf⟩ := hD.formula
  obtain ⟨δ', hδ', hf'⟩ := hD'.formula
  obtain ⟨c, hd⟩ := exists_setup hs hr (lt_min hδ hδ')
  obtain ⟨κ, hk, he⟩ := c.exists_good
  refine ⟨c.op κ V (m+2), c.trace_op hk ht hV he, c.jet_op hk ht hV he, ?_⟩
  have h := c.compact_error hk ht hV hW hD
    (fun u z hz h => hf u z hz (lt_min_iff.mp (h.trans_lt hd)).1)
  have h' := c.compact_error hk ht hW hV hD'
    (fun u z hz h => hf' u z hz (lt_min_iff.mp (h.trans_lt hd)).2)
  have hs' := compact_sym_sq σ r τ hC (by rw [hr]; split <;> norm_num) m
  exact compact_post_mod h D'
    (compact_pre_mod h' (sym σ r (m+1)) (hs'.clm_comp (c.op κ V m)))

end Yamabe.Boundary.Poisson

end
end OAI

namespace OAI

/-!
Approximate Poisson extension with compact error, via separated
decaying exponentials cut off in the collar.
-/

public section
namespace Yamabe.Boundary.Transmission

open Sobolev Manifolds

local notation "T" => UnitAddTorus (Fin 3)
variable
  {X : Type} [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {t : Tube X T} {V : FramedVectorBundle X T E} {W : FramedVectorBundle X T F}
  {m : ℕ} [HighOrder m]
  {σ : Fin 4 → E →L[ℝ] F}
  {r : ℝ}

/-- Approximate Poisson extension on the stable branch (first order). -/
theorem poisson_one
    (ht : t.Regular) (hs : t.side ≠ .both)
    (hr : r = if t.side = .neg then 1 else -1)
    (hV : V.Compatible t) (hW : W.Compatible t)
    {D : V.bundle.SobolevSections (m+1) →L[ℝ] W.bundle.SobolevSections m}
    (hD : Flat σ t V W D)
    {b : Fin 3 → E →L[ℝ] E} (hb : ∀ i v, σ 0 (b i v) = σ i.succ v)
    {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
    (a : I →L[ℝ] Trace (m+1) E)
    (ha : IsCompactOperator ((r • ContinuousLinearMap.id ℝ _ + bhat b (m+1)).comp a)) :
    ∃ P : Trace (m+1) E →L[ℝ] V.bundle.SobolevSections (m+1),
      (∀ y, V.boundaryTrace t (m+1) (P y) = y) ∧
      IsCompactOperator ((D.comp P).comp a) :=
  Poisson.poisson_one ht hs hr hV hW hD hb a ha

/-- Approximate Poisson extension for a Laplace-type composition. -/
theorem poisson_two
    (ht : t.Regular) (hs : t.side ≠ .both)
    (hr : r = if t.side = .neg then 1 else -1)
    (hV : V.Compatible t) (hW : W.Compatible t)
    {D : V.bundle.SobolevSections (m+2) →L[ℝ] W.bundle.SobolevSections (m+1)}
    (hD : Flat σ t V W D)
    {τ : Fin 4 → F →L[ℝ] E}
    {D' : W.bundle.SobolevSections (m+1) →L[ℝ] V.bundle.SobolevSections m}
    (hD' : Flat τ t W V D')
    (hC : CliffordRelation σ τ) :
    ∃ P : Trace (m+2) E →L[ℝ] V.bundle.SobolevSections (m+2),
      (∀ y, V.boundaryTrace t (m+2) (P y) = y) ∧
      (∀ y, V.normalJet t (m+2) 1 (P y) = r • muDrop (m+1) y) ∧
      IsCompactOperator ((D'.comp D).comp P) :=
  Poisson.poisson_two ht hs hr hV hW hD hD' hC

end Yamabe.Boundary.Transmission

end

end OAI
