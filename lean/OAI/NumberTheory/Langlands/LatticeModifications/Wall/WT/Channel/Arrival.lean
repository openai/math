module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Cinema.Rerun
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScaleSightline

/-!
# Arrival on reruns

This extends `arrival` of Sightline. Same Cinema, station, bare readings;
any measured prices; different lifts, to a different paid category.
We still get composed
convergence from paid at the target to bare at the source.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel

open Ordnance ChartBook _root_.Filter Lab Film Euler _root_.Topology Till AG Space
open scoped Film.DepthModule CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  {p : Freight (A.alcove d) b f}
  (h : Channel p i j e)

include h

theorem arrival_rerun [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant τ)} {m : Seal.Mode} {D : ℕ} {r : b.Stand P}
    (c : r.Cinema m D) {Y : B.Rig} (y : b.shelf.Active Y)
    {t : P.Passbook (b.q Y).dir} (eqp : t.till.Equipped D) (u : c.Rerun y eqp)
    {a z} (src : a ∈ (A.alcove d).purse) (carry : p.Carries a z)
    (ripe : z ∈ ChartBook.ripe y)
    {F : Matinee (A.alcove d)} (v : F.Valid)
    {X : ℕ → (P.sec m).C.Obj} {Z : ℕ → ℕ → t.till.home.C.Obj}
    {k : ℝ} (pan : Matinee.Pan f.call f.width k F (fun n => r.matinee m D (X n)))
    (pull : ∀ n, t.Pull m (X n) (Z n)) :
    Tendsto (fun n =>
        watch (.ofRat f.width) (watch (b.q Y).dir.old
          (checkOut y (parchment eqp (Z n.1 n.2)) z)))
      (UFrame.omega.f.curry UFrame.omega.f)
      (𝓝 ((k : ℂ) • v.redeem a)) :=
  Stand.Cinema.iterated_limit
    (pan.redeem v (fun n => c.matinee_valid (X n)) h.sa h.sb h.pg src carry)
    (fun n =>
      tendsto_linear_degree (L := fun _ => watch (.ofRat f.width))
        (.of_forall fun j => (watch_degree _ _).trans (paid_degree eqp y _ (Z n j)))
        (u.earns (pull n) ripe) (fun _ => tendsto_const_nhds))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel
