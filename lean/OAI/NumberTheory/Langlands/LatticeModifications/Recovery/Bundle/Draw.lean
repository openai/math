module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Flight
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Mature
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Theorem
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Collect

/-!
# Recovery from mature samples

As in `../../Scene/Ripen`, sampling issues yield reward.
We retain the sample property *of* the revival.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle

open _root_.CategoryTheory DG Lab _root_.Filter Wall Till
open scoped NNRat

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} {b : Bundle U Q} {d : ℕ}
    {f : (A.sec m).C ⟶ b.mixFlat.C}
    {G : Graph} {k : G.Map A.seed} {s : ∀ i, G.Dap (b.B i).seed}

variable [BookLaw] [Price.InitialAPI] [SealLaw]

theorem draw
    (e : b.Intact f d) (v : A.Ready)
    (fleet : @Till.Fleet _ _ _ _ U b.T (inferInstanceAs (Module ℚ≥0 Q.E)) d)
    (dense : A.Dense m k)
    (t : Graph.Dap.Total U.f s)
    (bare : (Catalog.family U b.flat).Samples s
      ((A.gen m).pre k) (fun i => (b.B i).gen b.n) f)
    (paid : ∀ x, Mature U b.T (fun i => ((s i).fill (b.P i).seed).obj x)) :
    b.Recovered f d k s := by
  let C := Catalog.family U b.paid
  have l := e.league
  have bulk : C.bup.RepBulk (fun i => (s i).fill (b.P i).seed) :=
    fun x => l.bulk (paid x)
  let x := bulk.load.post C.bup.q.h
  have i : C.bup.Issues (fun i => (s i).fill (b.P i).seed) x :=
    ⟨_, bulk.iso, ⟨.refl _⟩⟩
  have c : (A.pre k).Promise m U b.B b.n b.paid x (fun i => (b.P i).seed) (A.crop m k ≫ f) := by
    intro D z h k' H K a g r
    apply (((bare.comp (v.crop m k).1).via t z g).row t z r).unique z
    exact (a.issues i).change (Catalog.lenient z) (t.fill_post _ _)
  have y (j) : b.sun.Ward (x.obj j) :=
    l.mature_ward (x := bulk.load.obj j) (paid j)
  obtain ⟨_,n⟩ := e.nest
  obtain ⟨w,r,⟨iso⟩⟩ := n.draw e v dense c y
  exact ⟨⟨e,v,_,_,dense,_,c,y⟩, fleet, t, bare, w, r,
    i.iso (fun _ => ⟨.refl _⟩) ⟨iso.symm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle
