module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Logfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Icebox
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Provender
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Combo
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party.Drinkup

/-! Combine the shows. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Wall Drift _root_.Filter MGL Supply

variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {hub : Col} {f : Face} {t : Tuner}
    (a a' : Antenna S B hub f t)
    [VelocityKit.{0}] [Serre.Available.{0}] 

namespace Chalet
variable {a} (c : a.Chalet)
variable {a' c}
  {rr : Roster} {sh : Shape rr} {A : Ordnance sh}
  {p : Pantry A} {o : Oven p.I} {b : Buffet}
  {r : c.Rink} {D : Dress} {x d R w ε η z : ℝ}

public lemma promotes (wear : Together a a' b D)
    (small : 6*ε ≤ η)
    (hot : c.Burns a' p b o.tension x d r D z)
    (low : c.Cooled a' b R ε r D z)
    (n : b.n = S.clock.totalDim)
    (fund : b.Funds (a.s.haul (b.N*b.q)) R w ε)
    (g : p.Good) (l : p.Loaded o) (cr : p.Range o b)
    (save : ∀ U, p.Pools U x d → p.Wells U b.τ ε) :
    Stars a a' D z η := by
  obtain ⟨m,h,U,v,G,gG,warm⟩ := hot
  obtain ⟨H,gH,cool⟩ := low
  let both := fun b : Bool => if b then G else H
  have safe (i) : Good a a' (both i) z := by cases i;exact gH;exact gG
  exact ⟨_,combo_good safe,fun P watch =>
    P.feast g l cr fund small h (save U v) (wear.lead.mass wear.toSizes n)
      (warm P (watch.of_combo true)) (cool P (watch.of_combo false))⟩

end Chalet
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
