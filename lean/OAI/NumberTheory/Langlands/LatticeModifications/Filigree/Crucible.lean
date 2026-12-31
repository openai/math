module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Pouring.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Richer

/-!
Point generation addendum to Oriel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter Supply KH PIT
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {D : Daylight S} {H : Legend.Patch l}

theorem mintPour (up : FinUp D o l) (tp : Temperate o D H)
    (ab : Abundant o D H) : Pouring o D H := by
  constructor
  · intro g a I U y d T F' f j K v hc pay
    obtain ⟨M,s,k,cut,full⟩ := pay.redeemed ab hc
    have hp := hc.sound.pos K
    refine ⟨M,s,k,cut,fun sh u => ⟨hc.morning cut hp (by linarith),?_⟩⟩
    intro _ _ _ _ live pos tier
    exact (full tier live pos).secured sh u
  intro g a I U y d T F' f j K v x b A n hc pay tier live pos s₀ earns morn k₀ wax
  obtain ⟨M,s,k,cut,full⟩ := pay.redeemed ab hc
  have r := full tier live pos
  have hp := hc.sound.pos K
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨R,lo⟩ := r.enough.plenty _ he
  have mix := hc.upper up tp hp (by linarith) tier live pos
    (Sum.elim (fun _ : Unit => s₀) s.mint)
    (fun | .inl _ => earns | .inr m => s.earns cut m)
    (fun | .inl _ => morn | .inr m => hc.morning cut hp (by linarith) m)
    (Sum.elim (fun _ => k₀) (fun m i => k m i b (glyph d A i)))
    (fun | .inl _ => wax | .inr m => r.wax m)
    (({()} : Finset Unit).disjSum R) _ he
  simp only [Finset.sup_disjSum, Finset.sup_singleton, Sum.elim_inl, Sum.elim_inr] at mix
  filter_upwards [mix, lo, r.enough.sup_le R] with i hi lo sub
  have pu := (T i).unit_pos B.gears (glyph d A i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (gap_nonneg ..) pu.le),
    div_lt_iff₀ pu]
  apply lt_of_le_of_lt (gap_anti_right sub _)
  rw [gap_eq]
  linarith [mul_pos hε pu]

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
