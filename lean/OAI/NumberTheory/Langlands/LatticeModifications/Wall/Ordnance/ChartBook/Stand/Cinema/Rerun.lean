module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Cinema.Drawing
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRecord
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Reprints.LinotypeCore

/-!
# Cinema reruns

Recover measurements on an earlier section object also via a new paid Venue.
Specifically, use a new passbook with equipped till, satisfying
`Reprints` (which ensures same wage on each eligible script). We prove it's
still a Booth and still recovers the same answers: for any lift it computes
the same polynomial limits (for eligible scripts and for ripe prices).
Compare `Cinema.earns` (OnAir).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance.ChartBook.Stand.Cinema
open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film
open scoped Film.DepthModule

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {B : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {n : Seal.Mode} {D : ℕ}
    {r : b.Stand B} (h : r.Cinema n D)
    {X : A.Rig} (x : b.shelf.Active X)
    {p : B.Passbook (b.q X).dir} (e : p.till.Equipped D)

/-- Earnings through `p` (equipped as usual): `Booth` validity
(so has bona fide ticket lifts), collapse of paid answers
to the same matinee answers. -/
structure Rerun : Prop where
  booth : p.Booth n D
  collapse {Y Z} : p.Pull n Y Z →
    ∀ {s}, (b.q X).dir.Eligible s →
      Tendsto (fun i => watch (b.q X).dir.old
        (p.till.register.read s (Z i))) UFrame.omega.f
          (𝓝 ((r.matinee n D Y).showAt X s))
  earns {Y Z} : p.Pull n Y Z →
    ∀ {u}, u ∈ ripe x →
      Tendsto (fun i => watch (b.q X).dir.old
        (checkOut x (parchment e (Z i)) u)) UFrame.omega.f
          (𝓝 ((h.matinee_valid Y).redeem u))

theorem rerun (k : p.Reprints (r.book X) n D) : Rerun h x e := by
  have val := h.booth x
  have booth : p.Booth n D := ⟨k.valid,val.ready,val.staffed,k.sold⟩
  have earn {Y Z} (f : p.Pull n Y Z) {s} (l : (b.q X).dir.Eligible s) :
      Tendsto (fun i => watch (b.q X).dir.old
        (p.till.register.read s (Z i))) UFrame.omega.f
          (𝓝 ((r.matinee n D Y).showAt X s)) := by
    have eq : p.film n D Y s = (r.book X).film n D Y s :=
      congrArg (spool D) (funext fun J =>
        congrFun (k.same (l.scaleGloss x.healthy.valid J)) Y)
    change Tendsto _ _ (𝓝 ((r.book X).film n D Y s))
    exact eq ▸ booth.collapse f l
  refine ⟨booth,fun f _ l => earn f l,?_⟩
  intro Y Z f u hu
  rw [hu (h.matinee_valid Y)]
  have hv := record_mem x u
  change Tendsto (fun i => watch _ ((parchment e (Z i)).sketch (record x u))) _ _
  generalize record x u = v at hv ⊢
  induction hv using Submodule.span_induction with
  | mem _ g =>
    obtain ⟨s,l,rfl⟩ := g
    simp_rw [Paper.sketch_chip _ l,Matinee.Valid.chip_kiosk]
    exact earn f l
  | zero => simp_rw [Paper.sketch_zero,map_zero]; exact tendsto_const_nhds
  | add _ _ a b c d => simp_rw [Paper.sketch_add _ a b,map_add]; exact c.add d
  | smul c _ a d => simp_rw [Paper.sketch_smul _ _ a,map_smul]; exact tendsto_const_nhds.smul d

end Ordnance.ChartBook.Stand.Cinema

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
