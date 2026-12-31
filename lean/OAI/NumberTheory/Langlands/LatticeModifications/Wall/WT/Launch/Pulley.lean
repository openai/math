module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Grow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Launch

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT

open Ordnance AG Space _root_.Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {d : Dial S σ} {D : Dial S τ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    [Subsingleton R.I]

/-- The chamber measurement is compatible with addition of widths.
The self case (use `takes_itself`) gives all the channel results in
particular for the chamber measurement itself. -/
theorem Launch.widen (h : Launch R)
    (r : Roomy A) (t : A.D.Portrait)
    (v : d.Valid) (w : D.Valid)
    (incl : d.Includes D f)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) :
    let p := Freight.widen (A.alcove d) (A.alcove D) f
    Channel p i j e ∧
    shipped p i j e = measure A D i j e ∧
    ∀ (C : Canvas A.D) {F : Matinee (A.alcove D)} (g : F.Valid),
      broadcast p i j e C g = feature C ((charged R).sign A D i j e) F := by
  intro p
  have := h.plateau
  have k := h.sound (r.ready t)
  exact ⟨grow_channel k r.body r.armed incl v w,
    LinearMap.ext (grow_charge k r.body r.armed incl v w),
    fun C _ g => grow_broadcast k r.body r.armed incl v w C g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
