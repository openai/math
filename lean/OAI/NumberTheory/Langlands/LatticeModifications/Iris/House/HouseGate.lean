module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.House
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Visibility
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.HouseTerms
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Atlas.GateDisplay

/-!
# Gate assembly
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Worth

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S}

open PIT Custodian Supply Filter

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {r : PIT.Station I} {A : Atlas r h}
  {e : Eagle s Ω}


namespace House

private lemma meter (v : Vista e) (z : Booklet h A.b s.Pair) (a : ℝ) :
    BeamTest.meter z A.D.epoch.inn A.W Ω a = A.meter v.g z a := by
  unfold BeamTest.meter Atlas.meter
  simp_rw [v.mark]
  rfl

theorem Standing.marquee [PrintingKit] [Visibility]
    {w : House A e} {v : Vista e} {H J : Qty}
    (k : w.Standing) (j : w.Awards v H J)
    {b : Bid} (good : b.Good) (wb : v.b.Weakens b) :
    Marquee r (lx s) (ly s) H J
      (fun x => S.clock.lenRR 0 (S.clock.bleed ((x:ℝ) • v.u)))
      S.clock.totalDim (S.clock.kappa 0 s.w) b
      (BeamTest.meter w.z A.D.epoch.inn A.W Ω) Ω := by
  intro a ha y hy δ hd c _ narrow area
  have le : v.b.k * a ≤ y := (mul_le_mul_of_nonneg_right wb.k ha.le).trans hy
  have py : (0:ℚ) < y := by exact_mod_cast (mul_pos good.k_pos ha).trans_le hy
  have dmg : 0 ≤ b.damage δ := mul_nonneg good.c_pos.le (Real.rpow_nonneg hd.1.le _)
  have gross (x : ℚ) : S.clock.lenRR 0 (S.clock.bleed ((x:ℝ) • v.u)) = v.g.gross x :=
    (k.eagle.province.gross _).symm.trans (v.gross k.eagle _).symm
  rw [funext gross,meter v,← v.mass]
  apply Atlas.beaming v.g w.z k.valid j.sunny (v.area ▸ area) dmg
    (v.damage wb hd narrow) ha le w.x w.y
  · exact fun _ => j.satellite py
  intro x hx F G m d f g
  exact ⟨(k.mounted d).toMounted.iso,
    j.root hx d.west f,
    k.pair j d hx py f g,
    fun _ p => k.falls_paid d p _⟩

end House
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
