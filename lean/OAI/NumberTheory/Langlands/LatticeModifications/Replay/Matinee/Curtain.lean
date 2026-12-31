module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee.Block
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee.Realize
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Balcony
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.ChromeHarvest

/-! # The matinee curtain -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee

open Recording Fock Obstruction Filter
open scoped Ac

section
variable {C D : Ac.{0}} {X Y Z X' Y' Z' : C}
variable {f : Mor X X'} {g : Mor Y Y'} {h : Mor Z Z'} {i : IsoA X Y} {i' : IsoA X' Y'}

private lemma flip (p : f ≫ₐ i'.hom = i.hom ≫ₐ g) :
    g ≫ₐ i'.symm.hom = i.symm.hom ≫ₐ f := by
  have k := congrArg (fun z => i.symm.hom ≫ₐ z ≫ₐ i'.symm.hom) p.symm
  simpa using k

private lemma paste {j : IsoA Y Z} {j' : IsoA Y' Z'}
    (p : f ≫ₐ i'.hom = i.hom ≫ₐ g) (q : g ≫ₐ j'.hom = j.hom ≫ₐ h) :
    f ≫ₐ (i'.trans j').hom = (i.trans j).hom ≫ₐ h := by
  simp
  rw [← Mor.seq_assoc,p,Mor.seq_assoc,q]

private lemma through (L : AF C D) (p : f ≫ₐ i'.hom = i.hom ≫ₐ g) :
    L.map f ≫ₐ (L.iso i').hom = (L.iso i).hom ≫ₐ L.map g := by
  have h := congrArg L.map p
  rw [L.map_seq,L.map_seq] at h
  exact h

private lemma chain {E K : Ac.{0}} (L : AF C D) (N : AF D E) (O : AF E K)
    {U : D} {W : E} {T : K}
    (a : IsoA X Y) (b : IsoA U (L X)) (c : IsoA (N U) W) (d : IsoA (O W) T) :
    (O.iso ((N.iso (b.trans (L.iso a)).symm).trans c)).trans d =
      (((L.seq N).seq O).iso a.symm).trans
        ((O.iso ((N.iso b.symm).trans c)).trans d) := by
  apply IsoA.ext
  simp [AF.map_seq]

end

section

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {C M D : Ac.{0}} [Abel C] [Abel M] [Tensor C] {A : Auditorium C M}
    [Abel D] [Tensor D] [Measured D]

variable (d : Duet P.duo A) (l : TFun C D)
variable (ex : l.Exact) (rank : ∀ X, len D (l X) = A.r X)

private def balcony (ex : l.Exact) (rank : ∀ X, len D (l X) = A.r X) : Balcony P D where
  left := d.left.seq l.toAF
  right := (d.right.seq A.w.see).seq l.toAF
  flat := (d.pair.seq A.w.see).seq l.toAF
  exact := (d.pair_exact.seq A.good.see_exact).seq ex
  left_len X := (rank _).trans (d.left_rank X)
  right_len Y := (rank _).trans ((A.r_see _).trans (d.right_rank Y))
  amount Z := (rank _).trans ((A.r_see _).trans (d.pair_rank Z))
  openUp X Y :=
    (l.iso ((A.w.see.iso (d.iso.app X Y).symm).trans (A.w.over ..))).trans
      (l.mul _ _).symm
  natural f g := paste (through l.toAF (paste
    (through A.w.see (flip (d.iso.natural f g)))
    (A.good.natural _ _))) (flip (l.mul_nat ..))

variable {E : R.LastEdge} (F : Film E P h) (U : Coals₀ (R.X 1)) (b : Spin h)
variable {I J : Type} (u : (J → Bool) → h.Index)

private lemma seating (t : (R.Q 0).Ioc R.f (R.f+1) (E.L.obj U.val))
    (ξ : I → J → Bool) (i j : I) :
    seat l (b.pair d u F U t) ξ i j =
      (balcony d l ex rank).seat b (fun k => u (ξ k)) F U t i j :=
  chain d.pair A.w.see l.toAF (F.cast b (u (ξ i)) U t) (d.iso.app ..)
    (A.w.over ..) (l.mul ..).symm

end

theorem curtain [HasDeskWidth] [Serre.Available.{0}] [HasFlexExtension]
    (ward : Ward) (upper : WidthBound) : Curtain := by
  intro R s h P c gain hc hg sig b vertices armed pair sell
  obtain ⟨C,M,_,_,_,_,_,_,A,⟨d⟩⟩ := pair
  obtain ⟨tiny,N,_,_,_,q,k,hk,eq,rq,H,one,seed⟩ := armed
  have pos : 0 < H := zero_lt_one.trans_le one
  obtain ⟨D,_,_,_,_,_,_,_,l,ex,rank,stock⟩ :=
    realize d tiny hk eq rq pos.le seed
  obtain ⟨ε,sm,no⟩ := block ward upper sig b d hc hg vertices ex rank pos stock
  obtain ⟨Z,_,lots⟩ := sell ε sm
  obtain ⟨m,η,ρ,e,r,late⟩ := no Z
  obtain ⟨v,yes⟩ := lots m η ρ e r
  obtain ⟨t,⟨E,F,U,g,k,n,tests⟩,bad⟩ := (yes.and_eventually (late v)).exists
  refine bad _ g k ((rank_mass _).trans n) ?_
  intro lo J _ u
  refine ⟨b.pair d u F U k.heartT, ?_⟩
  intro I _ ξ
  simp only [seating d l ex rank]
  exact tests lo k.heartT b (balcony d l ex rank) (fun i => u (ξ i))

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee
