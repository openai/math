module

public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Bright
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Accord
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

import OAI.NumberTheory.Langlands.ActionA.CoherentOn
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Maximality of fresh dust multipliers

The eye-power action needed here
is already part of a full lamp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac
open Supply PIT SpinFresh

namespace TokensMS

open CategoryTheory.Langlands

variable {B : Bench} {p : Lamp B}

theorem spec (hp : p.Full) (d : p.eye.Power) :
    d.T.semi.RotorSpec B.rank (len _) := by
  apply ActionA.RotorSpec.semi
  refine ⟨⟨B.rank_nonneg,fun e => B.rank_eq (B.F.iso e),B.rank_bip,B.rank_tensor⟩,
    ?_, fun Y => (d.scales Y).exact,
    fun X Y => ((d.scales Y).len_mul X).trans (mul_comm ..)⟩
  apply ActionA.coherent_of_ext_class AF.Exact (fun _ => (d.scales _).exact)
  · intro _ _ t u _ _ _ _ _ h
    exact u (t h)
  intro _ _ t _ a b agree X
  obtain ⟨Y,f,h⟩ := hp.roof X
  have c : d.T.CoherentOn (p.eval Y) :=
    ((ActionA.regular_coherent _).on Y).map d.m.promote
  exact (t.map_epic h).cancel.mp (by rw [a.natural,b.natural,agree _ c])

theorem spins (hp : p.Full) (d : p.eye.Power)
    {X : B.N} {v : Spigot X} (h : Fire.Open B.rank v) :
    Spins d.T.semi B.rank (len _) v := by
  obtain ⟨_,_,_,epi,rot,e⟩ := h
  rw [← e]
  exact (spins_rotor (spec hp d) rot).post epi

theorem Fresh.spins (hp : p.Full) (d : p.eye.Power)
    {w : Dust.Mill B.N Badge} {F}
    (hw : Fresh w F B.rank)
    {H j} (h : H ⊆ F.powerset) (hj : j ∈ H) :
    Spins d.T.semi B.rank (len _) ⟨_,w.r.turn H j⟩ :=
  TokensMS.spins hp d (hw H h j hj)


/-- Can be used even in a many-slot contest. -/
theorem matchesOpen {N : Ac.{0}} [Tensor N] {rank} {Y : N} {v u : Spigot Y}
    (h : Fire.Open rank v) (hu : rank u.carrier = 1) :
    SpinFresh.Match rank v u := by
  obtain ⟨_,_,_,epi,rot,rfl⟩ := h
  exact .project rot epi hu

theorem Fresh.match {w : Dust.Mill B.N Badge} {F}
    (hw : Fresh w F B.rank)
    {H j} (h : H ⊆ F.powerset) (hj : j ∈ H)
    {u} (hu : B.rank u.carrier = 1) :
    SpinFresh.Match B.rank ⟨_,w.r.turn H j⟩ u :=
  matchesOpen (hw H h j hj) hu

/-- Every independent competitor specified with active arrows on its
own supports is available, by exhibiting its battery explicitly. -/
theorem battery (hp : p.Full) {R Y : B.N} (g : B.Arr R (Y ⊗ₒ R))
    {b} (hb : B.S.Bank b) (hg : B.s.Supports b g) :
    ∃ (v : Spigot Y) (e : IsoA (B.F R) (B.F v.carrier)),
      B.rank v.carrier = B.rank R ∧ B.s.Supports b e.hom ∧
      e.hom ≫ₐ B.F.map v.val = g ≫ₐ B.A.wl Y e.hom := by
  obtain ⟨E,u,_,hu,x,t⟩ := Bench.HasSpread.one hp.spread hb hg
  have c : (tRUnit (Y ⊗ₒ R)).inv ≫ₐ (tAssoc ..).hom = Y ◁ₐ (tRUnit R).inv := by
    apply (tRUnit (Y ⊗ₒ R)).hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq,← tAssoc_tRUnit,Mor.seq_assoc,← wl_seq,IsoA.hom_inv,
      tMap_aid,Mor.seq_aid]
  let e := B.A.addIso u R
  refine ⟨⟨_,x ≫ₐ (tAssoc ..).hom⟩,e,(B.rank_eq e).symm,hu.addIso R,?_⟩
  dsimp only
  rw [B.F.map_seq,t,Active.openR,Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv_seq]
  congr 1
  change (B.F.map (tRUnit _).inv ≫ₐ B.A.wl (Y ⊗ₒ R) u.hom) ≫ₐ _ =
    B.A.wl Y (B.F.map (tRUnit R).inv ≫ₐ B.A.wl R u.hom)
  rw [Mor.seq_assoc,B.A.wl_assoc,B.A.wl_seq,B.A.wl_passive,← c,B.F.map_seq,Mor.seq_assoc]

end TokensMS

end OAI.NumberTheory.Langlands.LatticeModifications
