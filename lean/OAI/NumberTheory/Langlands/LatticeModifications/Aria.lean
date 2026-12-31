module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
import OAI.NumberTheory.Langlands.LatticeModifications.Nominal

/-!
# Soundness from the mass formula

Unpack the contact formula on the nominal clock in terms of horizontal
widths, then extend to all widths. Combine height and gross yield to
obtain the basic summit properties.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall AG ClockData ClockData.PeakWidth

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

namespace Airspace

variable (a : Airspace s)

lemma panel_dim (j) : a.shape.panelDim j = S.clock.dim (a.panel j) :=
  (s.q.arr false).panelDim_eq _

lemma panel_dim_symm (i) : S.clock.dim i = a.shape.panelDim (a.panel.symm i) := by
  rw [panel_dim,Equiv.apply_symm_apply]

lemma signed_arrange (w) : a.shape.signed (a.arrange w) =
    a.arrange (S.clock.signed w) := by
  funext ⟨_,j⟩
  cases j <;> rfl

lemma signed_rows (z) : a.shape.signed (a.rows z) =
    a.arrange (S.clock.signed (S.clock.span z)) :=
  a.signed_arrange (S.clock.span z)

lemma symm_arrange (w) : a.arrange w ∘ a.panel.symm = w :=
  funext fun i => congrArg w (a.panel.apply_symm_apply i)

lemma Valid.symm_speed {a : Airspace s} (h : a.Valid) :
    a.fan.speed ∘ a.panel.symm = s.w :=
  funext fun i => (h.panel_speed _).trans (congrArg _ (a.panel.apply_symm_apply i))

end Airspace

namespace Summit

variable {t : EaglePath s} {Ω : Set (Offset S.n K)} (σ : Summit t Ω)

lemma estate_L (i z) : σ.estate.L i z =
    (σ.X i).farm.hrz (t.air.rows (total z)) + ap z • (σ.X i).P.xi := rfl

lemma estate_pull {i j f} (h : f ∈ σ.F.bunker.moves i j) (z) :
    EPicR.pull f.map (σ.estate.L i z) = σ.estate.L j z := by
  erw [estate_L,estate_L,map_add,map_smul,σ.F.pull_xi h,σ.F.pull_hrz h]
  rfl

lemma sound_of_mass
    (valid : t.Valid)
    (dim : ∀ i, 0 < S.clock.dim i)
    (average : σ.A.D.Average σ.ν₀)
    (height : ∀ i, t.air.Height (σ.X i) t.rent)
    (paid : ∀ {ν}, σ.A.D.Balanced ν → (σ.L ν).Paid)
    (mass : ∀ {ν}, σ.A.D.Balanced ν → ∀ (i w) {j : ℝ}, 0 ≤ j →
      (σ.crop ν i).gross ((σ.X i).farm.hrz w + j • (σ.X i).P.xi) =
        ν 1 * S.clock.contact (t.fan.speed ∘ t.air.panel.symm)
          (t.air.shape.signed w ∘ t.air.panel.symm) j) :
    σ.Sound := by
  have pol : σ.estate.Sound := {
    toPolicy := σ.solid.policy
    pull := σ.estate_pull
    wide_add := PeakRent.Wide.add
    wide_smul h g := PeakRent.Wide.smul h g
    access := by
      obtain ⟨i⟩ := σ.solid.policy.inhabited
      exact fun h => ⟨i,(height i).access h⟩ }
  refine ⟨valid,dim,average,pol,paid,?_,height⟩
  intro ν h
  refine pol.gross_raw (paid h.toBalanced) _ (congrArg (2 * ·) t.dim) ?_
  intro i z hz
  refine (mass h.toBalanced i (t.air.rows (total z)) hz).trans ?_
  rw [t.air.signed_rows,t.air.symm_arrange,valid.air.symm_speed,h.total,one_mul]
  rfl

end Summit
end OAI.NumberTheory.Langlands.LatticeModifications
