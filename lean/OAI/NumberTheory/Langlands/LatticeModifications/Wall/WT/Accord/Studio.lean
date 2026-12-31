module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleCurtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Projection

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open AG _root_.Filter Lab Setting Lamp Mint Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a b : ℕ} {d : Dial S σ} {d' : Dial T τ}
    {i : R.I}
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {p : Freight ((A.usingLabels B.D).alcove d) E.chart f}
    {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {I : Interval} {r : ℕ → ℕ} {L : ∀ {a}, Input S i a → Input T i (r a)}

open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [PlateauAPI R]

open Film _root_.Topology Euler
open scoped CoeffNorm

namespace Accord
variable {M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word}
    (h : Accord A B d' i g p I j e e' M)

variable (armed : B.Armed)

include h
lemma leftChannel : Channel p i j e := ⟨h.left,h.ga,h.gc,h.freight⟩

include armed
lemma rightChannel : Channel (Freight.widen (B.alcove d') E.chart g) i j e' :=
  ⟨h.right,h.gb,h.gc,h.w.widen_good armed h.b0.body (chamber_valid h.b0.body h.hd')⟩

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma imported_eq (z) :
    h.imported z = WT.shipped (Freight.widen (B.alcove d') E.chart g) i j e' z :=
  (h.w.carries h.b0.body h.hd' h.gb (h.right.stable z)).unique
    (h.right.shipped h.gb (h.rightChannel armed).pg z) (h.rightChannel armed).pg h.gb

variable (C : Canvas B.D)
    (MC : MarkCH C.rep (S.profile i).word →ₗ[ℂ] MarkCH C.rep (T.profile i).word)
    {I₀ : Type*} [Finite I₀] {F : I₀ → Matinee E.chart} (v : ∀ t, (F t).Valid)


open MvPolynomial

/-- On every finite family of joint matinees, both measurements on
transported marks at continuous weights can be realized exactly,
simultaneously, at step weights. Hence by montage the discrepancy is
*literally* the global vertical discrepancy. -/
theorem replay
    (step : ∀ {a} (x : Input S i a) u, M (MarkCH.inject B.D.stepRep x u) =
      MarkCH.inject B.D.stepRep (L x) u)
    (move : ∀ {a} (x : Input S i a) u, MC (MarkCH.inject C.rep x u) =
      MarkCH.inject C.rep (L x) u) (z) :
    ∃ w, ∀ t,
      broadcast p i j e C (v t) z = (v t).redeem (WT.shipped p i j e w) ∧
      broadcast (Freight.widen (B.alcove d') E.chart g) i j e' C (v t) (MC z) =
        (v t).redeem (h.imported (M w)) := by
  let Lc t := broadcast p i j e C (v t)
  let Rc t := broadcast (Freight.widen (B.alcove d') E.chart g) i j e' C (v t)
  let wide := LinearMap.pi (fun t => (Lc t).prod (Rc t ∘ₗ MC))
  let thin := LinearMap.pi (fun t => ((v t).redeem ∘ₗ WT.shipped p i j e).prod
    ((v t).redeem ∘ₗ h.imported ∘ₗ M))
  suffices e : (LinearMap.range thin).mkQ ∘ₗ wide = 0 by
    obtain ⟨w,g⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun e z)
    exact ⟨w,fun t => Prod.mk.inj (congrFun g.symm t)⟩
  apply MarkCH.inject_ext
  intro a x y
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change wide _ ∈ LinearMap.range thin
  let P t := restrictTotalDegree ρ ℂ (F t).dim
  let out w : (t : I₀) → P t × P t := fun t =>
    (⟨Lc t (MarkCH.inject C.rep x w),
      (mem_restrictTotalDegree ..).mpr (broadcast_degree ..)⟩,
     ⟨Rc t (MC (MarkCH.inject C.rep x w)),
      (mem_restrictTotalDegree ..).mpr (broadcast_degree ..)⟩)
  have con : Continuous out := by
    refine continuous_pi (fun t => Continuous.prodMk ?_ ?_)
    · exact (h.leftChannel.continuous (p := p) C (v t) x).subtype_mk _
    · refine Continuous.subtype_mk ?_ _
      simp_rw [move]
      exact (h.rightChannel armed).continuous C (v t) (L x)
  let board := LinearMap.pi (fun t : I₀ =>
    ((P t).subtype.prodMap (P t).subtype).comp (LinearMap.proj t))
  let ok := (LinearMap.range thin).comap board
  change out y ∈ ok
  refine C.embark_dense.induction_on y (ok.closed_of_finiteDimensional.preimage con) ?_
  intro z
  refine ⟨MarkCH.inject B.D.stepRep x z,?_⟩
  change thin _ = wide (MarkCH.inject C.rep x (C.embark z))
  ext t : 1
  refine Prod.ext (h.leftChannel.step (p := p) C (v t) x z).symm ?_
  change (v t).redeem (h.imported (M (MarkCH.inject B.D.stepRep x z))) =
    Rc t (MC (MarkCH.inject C.rep x (C.embark z)))
  rw [step,move,h.imported_eq armed]
  exact ((h.rightChannel armed).step C (v t) (L x) z).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Accord
