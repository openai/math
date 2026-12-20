module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Stages
public import OAI.NumberTheory.RankCircuits.LT.Outer.Harness
public import OAI.NumberTheory.RankCircuits.LT.Theta.Dihedral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

theorem peak [Chebot] [CFT.Global] [Dihedral] : Peak := by
  intro o L _ _ l
  have ac := allComplex ((l (Classical.arbitrary _)).le.trans o.quats_inside)
  obtain ⟨J,f,n,t,two,aj,χ,h⟩ := l.harness
  obtain ⟨x,kills,bad⟩ := h.witness
  obtain ⟨S,cof,a,occ,tone⟩ :=
    Dihedral.occurs t two ac χ h.cont h.fin h.prin
      ⟨x,kills, by rw [bad]; norm_num⟩ (h.fed.mono fun _ fed => fed.res)
  let S' := {p | p ∈ S ∧ Good L p ∧ Fed o t χ p}
  have high : High o S' a := by
    intro p hp v
    obtain ⟨w,e⟩ := Spot.under_surjective t.i v
    rw [tone p hp.1 v w e, hp.2.2.sat v w e]
  refine ⟨S',a,⟨ac,inter_mem cof (inter_mem (good_late _) h.fed),fun _ hp => hp.2.1,
    occ.recut (fun _ hp => hp.1) (by intros; rfl),?_,?_⟩,high⟩
  · intro p hp v σ
    rw [high p hp,high p hp,l.degree_equal hp.2.1 (v.under σ) v]
  · apply (supply aj χ h.cont h.fin h.prin bad).down t kills
    filter_upwards [cof] with p hp w e s
    have sp : t.Split (w.under t.i) := by
      by_contra ns; rw [Flight.stretch,ite_eq_right ns,two] at s; contradiction
    rw [tone p hp _ w rfl,ite_eq_left sp,e]
    norm_num

end OAI.NumberTheory.RankCircuits.LT.Outer
