module

public import OAI.NumberTheory.Langlands.LatticeModifications.XPPost
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Color
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MonoView
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Monitored earnings on rigs

Reading a rig through a one-sided lease gives a subroll of the
ambient wire roll on lives. Under postability and the line criterion
this reading is carried across a lens; see `Splice.align_port`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT _root_.CategoryTheory
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {D ι : Type} [AddCommGroup D] {eff : D → Prop}
variable {T : Type} [SmallCategory T]

omit [Serre.Available] in
private lemma pay_change
    {A B C : Ac} [Abel A] [Abel B] [Abel C] {F : AF A C} {G : AF B C}
    (f : F.Exact) (g : G.Exact)
    {X X' : A} {Y Y' : B} {s : Sb X} {s' : Sb X'} {t : Sb Y} {t' : Sb Y'}
    {i : IsoA X X'} {j : IsoA Y Y'} {z : IsoA (F X') (G Y')}
    (u : i.hom.push s = s') (v : j.hom.push t = t')
    (e : z.hom.push (F.sub s') = G.sub t') :
    ((F.iso i).trans (z.trans (G.iso j).symm)).hom.push (F.sub s) = G.sub t := by
  simp only [IsoA.trans,IsoA.symm,AF.iso,Mor.seq_push]
  rw [← f.sub_push,u,e,← g.sub_push,← v,← Mor.seq_push,IsoA.hom_inv,Mor.aid_push]

namespace Rig

structure Port (r : Rig x eff T) (ι : Type) where
  tag : (x.seeds eff).Obj → T → Entry I D
  head : Heading D ι
  duo : Duplex x.v.lamp D
  reader : Reader x.M D

namespace Port
variable {r : Rig x eff T} (p : r.Port ι)

abbrev sheet (c : (x.seeds eff).Obj) (t : T) : Sheet x.M.N D := ⟨r.packet c t, p.tag c t⟩
abbrev office : Office x.M D := ⟨x.v,p.duo⟩

def proceeds : Roll (x.seeds eff) T p.reader.heart.C where
  live := r.live
  obj c t := p.reader.obj (p.sheet c t)
  map c _ _ f := p.reader.map _ _ (r.boxNav c f)
  stroke e t := p.reader.map _ _ (r.boxEdge e t)

structure Monitored where
  eye : MonoView x.hedge.st p.head p.office p.reader
  valuable {c t} : r.live c t → Valuable x.hedge.st p.head (p.sheet c t)
  nav {t u} (c) (f : t ⟶ u) : r.live c t → r.live c u →
    (p.office.lease x.hedge.st).pass false (p.sheet c t) (p.sheet c u) (r.boxNav c f)
  edge {c d} (e : (x.seeds eff).edge c d) (t) : r.live c t → r.live d t →
    (p.office.lease x.hedge.st).pass false (p.sheet c t) (p.sheet d t) (r.boxEdge e t)

namespace Monitored
variable {p} (M : p.Monitored)

abbrev roll := p.proceeds.post (showAF M.eye.see)

include M

lemma fits : r.Fits := fun _ _ h => M.eye.ok (M.valuable h)

abbrev pay {c t} (a : r.live c t) := M.eye.ι (M.valuable a)
abbrev fee {c t} (a : r.live c t) :=
  M.pay a ≫ₐ (x.plan.totalIso _ (M.fits _ _ a)).inv

lemma natural {c d t u} (a : r.live c t) (b : r.live d u)
    (f : MX x.M (r.packet c t) (r.packet d u))
    (h : (p.office.lease x.hedge.st).pass false (p.sheet c t) (p.sheet d u) f) :
    M.eye.see.map (p.reader.map _ _ f) ≫ₐ M.fee b =
      M.fee a ≫ₐ x.plan.totalMap _ _ (x.v.map f) := by
  unfold fee
  apply (x.plan.totalIso _ (M.fits _ _ b)).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,
      Mor.seq_assoc,x.plan.totalMap_hom _ _ (M.fits _ _ a)]
  rw [← Mor.seq_assoc,Mor.seq_assoc _ _ (IsoA.hom _),IsoA.inv_hom,Mor.seq_aid]
  exact M.eye.lease_natural (M.valuable a) (M.valuable b) f h

def subroll : Subroll M.roll r.roll where
  live := id
  ι a := M.fee a
  monic a := (M.eye.monic (M.valuable a)).seq (IsoA.inv_monic _)
  map c _ _ f a b := M.natural a b _ (M.nav c f a b)
  stroke e t a b := M.natural a b _ (M.edge e t a b)

lemma paid {c t} (a : r.live c t) :
    (x.plan.totalIso _ (M.fits _ _ a)).hom.push (M.subroll.range a) =
      (M.pay a).range := by
  change Mor.push _ (M.fee a).range = _
  rw [← Mor.range_seq,fee,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]

end Monitored

abbrev due (c t) := p.office.rate (p.sheet c t) false

def Banked (R : Region x.M) :=
  ∀ c t, r.live c t → x.v.Posts x.hedge.st R (p.tag c t).width (p.due c t)

end Port
end Rig

namespace Projector

variable {P : Projector x y b} {r : Rig x eff T} {s : Rig y eff T}
variable {κ : Type} {p : r.Port ι} {q : s.Port κ}

/-- Line match on live readout pairs. -/
def BanksAgree (a : P.Admits) (p : r.Port ι) (q : s.Port κ) :=
  ∀ (c : (x.core.seeds eff).Obj) t,
    let c' := (x.take eff).obj c
    let d := (y.take eff).obj (a.vert eff c)
    r.live c' t → s.live d t → P.Lines (p.due c' t) (q.due d t)

lemma Splice.align_port
    (m : P.Splice r s) (a : P.Admits) (h : P.Plugged)
    (M : p.Monitored) (N : q.Monitored)
    {R : Region x.M} {R' : Region y.M}
    (bank : p.Banked R) (bank' : q.Banked R')
    (post : ∀ᶠ i in x.U.f, ∀ h, (P.scope.foot i h).lens.Issues (R i) R')
    (lines : BanksAgree a p q) :
    m.Align a h M.fits M.subroll N.subroll := by
  intro c t l l'
  have h₁ := (M.valuable l).swarm
  have h₂ := (N.valuable l').swarm
  have hp := bank _ _ l
  have hq := bank' _ _ l'
  obtain ⟨u,hu⟩ := hp.stock h₁
  obtain ⟨v,hv⟩ := hq.stock h₂
  have hh := (m.strip c.1.val t).post h hp hq post (lines c t l l') h₁ h₂ hu hv
  exact pay_change h.flash.left_scales.exact (Flash.right_scales _ _).exact
    ((M.paid l).trans (M.eye.claim (M.valuable l) u hu))
    ((N.paid l').trans (N.eye.claim (N.valuable l') v hv)) hh

end Projector

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
