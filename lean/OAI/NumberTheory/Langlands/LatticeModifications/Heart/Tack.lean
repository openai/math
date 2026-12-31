module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Truss
public import OAI.NumberTheory.Langlands.UFrame.Moves
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Pins for length ultraproducts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart

open scoped Ac
variable [Serre.Available.{0}] {I J : Type}

structure Tack (U : UFrame I) (H : I → Heart)
    (X : (step U H).C) (Y : ∀ i, (H i).C) (S : ∀ i, Sb (Y i)) where
  ok : (plan U H).ok Y
  ι : Mor X ((plan U H).obj Y ok)
  monic : ι.Monic
  range : ι.range = (plan U H).sub _ S

namespace Tack

variable {U : UFrame I} {V : UFrame J} {H : I → Heart}
    {X X' : (step U H).C} {Y Y' : ∀ i, (H i).C} {S : ∀ i, Sb (Y i)} {S' : ∀ i, Sb (Y' i)}
    {f : Mor X X'} {g : ∀ i, Mor (Y i) (Y' i)}

local notation "Ω" => plan U H

variable (p : Tack U H X Y S) (q : Tack U H X' Y' S')

def Sq (f : Mor X X') (g : ∀ i, Mor (Y i) (Y' i)) :=
  f ≫ₐ q.ι = p.ι ≫ₐ (Ω).map _ _ g

def iso (q : Tack U H X' Y S) : IsoA X X' :=
  p.monic.iso q.monic (p.range.trans q.range.symm)

lemma eq (q : Tack U H X' Y S) : (p.iso q).hom ≫ₐ q.ι = p.ι :=
  Mor.Monic.iso_hom ..

variable {p q}

lemma Sq.iso (a : p.Sq q f g)
    {Z Z'} {h : Mor Z Z'} {t : Tack U H Z Y S} {u : Tack U H Z' Y' S'} (b : t.Sq u h g) :
    f ≫ₐ (q.iso u).hom = (p.iso t).hom ≫ₐ h := by
  apply u.monic.cancel.mp
  rw [Mor.seq_assoc, q.eq, Mor.seq_assoc, a, b, ← Mor.seq_assoc, p.eq]

section
variable (ν : V.Reindex U)
local notation "E" => ν.ranked (fun i => Heart.C (H i))

def rank (p : Tack U H X Y S) :
    Tack V (H ∘ ν) ((E) X) (fun j => Y (ν j)) (fun j => S (ν j)) where
  ok := let ⟨a,h⟩ := p.ok; ⟨a,ν.tendsto.eventually h⟩
  ι := (E).map p.ι
  monic := (ν.ranked_scales _).exact.map_monic p.monic
  range := by erw [← (ν.ranked_scales _).exact.sub_range,p.range,ν.ranked_sub]; rfl

lemma Sq.rank (a : p.Sq q f g) :
    (p.rank ν).Sq (q.rank ν) ((E).map f) (fun j => g (ν j)) := by
  have t := congrArg (E).map a
  rw [AF.map_seq, AF.map_seq, ν.ranked_map] at t
  exact t
end

variable (p)

abbrev core (S : ∀ i, Sb (Y i)) := fun i => (S i).obj
include p in
lemma ok_core : (Ω).ok (core S) :=
  (Ω).ok_monic (f := fun i => (S i).incl) (fun _ => Sb.incl_monic _) p.ok

def pin : Tack U H ((Ω).obj _ p.ok_core) Y S where
  ok := p.ok
  ι := (Ω).map _ _ (fun i => (S i).incl)
  monic := (Ω).map_monic _ _ (.of_forall fun _ => Sb.incl_monic _)
  range := by rw [← (Ω).sub_range]; simp only [Sb.range_incl]

abbrev top : Mor X ((Ω).totalObj Y) := p.ι ≫ₐ ((Ω).totalIso _ p.ok).inv
lemma single : p.top.Monic := p.monic.seq (IsoA.inv_monic _)

def crest : IsoA X ((Ω).totalObj (core S)) :=
  (p.iso p.pin).trans ((Ω).totalIso _ p.ok_core).symm

lemma crest_incl :
    p.crest.hom ≫ₐ (Ω).totalMap _ _ (fun i => (S i).incl) = p.top := by
  apply ((Ω).totalIso _ p.ok).hom_monic.cancel.mp
  rw [Mor.seq_assoc,(Ω).totalMap_hom _ _ p.ok_core]
  simp only [crest, IsoA.trans, IsoA.symm, top, Mor.seq_assoc, IsoA.inv_hom_seq,
    IsoA.inv_hom, Mor.seq_aid]
  exact p.eq _

variable {p}

lemma Sq.top (a : p.Sq q f g) :
    f ≫ₐ q.top = p.top ≫ₐ (Ω).totalMap _ _ g := by
  apply ((Ω).totalIso _ q.ok).hom_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc p.top, (Ω).totalMap_hom _ _ p.ok]
  simpa only [Sq,Tack.top, Mor.seq_assoc, IsoA.inv_hom_seq,
    IsoA.inv_hom, Mor.seq_aid] using a

end Tack

namespace Clasp

variable {U : UFrame I} {H : I → Heart} {G : Ac.{0}} {E : AF G (step U H).C}
  {X Y Z : G} {x y z : ∀ i, (H i).C}
  {r : Clasp E X x} {s : Clasp E Y y} {t : Clasp E Z z}
  {f : Mor X Y} {g : Mor Y Z} {a : ∀ i, Mor (x i) (y i)} {b : ∀ i, Mor (y i) (z i)}

lemma Rel.cancel (v : s.Rel t g b)
    (m : ∀ᶠ i in U.f, (b i).Monic)
    (h : r.Rel t (f ≫ₐ g) (fun i => a i ≫ₐ b i)) : r.Rel s f a := by
  unfold Rel at *
  rw [r.map_seq s,r.lift_seq s,← v] at h
  exact ((plan U H).map_monic _ _ m).cancel.mp h

lemma Rel.change (v : r.Rel s f a) {a' : ∀ i, Mor (x i) (y i)}
    (e : ∀ᶠ i in U.f, a' i = a i) : r.Rel s f a' :=
  ((plan U H).map_congr_ae _ _ e).trans v

lemma exists_reseat (s : Clasp E Y y) (i : IsoA X Y) (m : ∀ᶠ j in U.f, (a j).IsIso) :
    ∃ r : Clasp E X x, r.Rel s i.hom a := by
  have ok : (plan U H).ok x := by
    obtain ⟨d,h⟩ := s.ok
    refine ⟨d, (m.and h).mono fun j v => ?_⟩
    exact ((len _).monic_le v.1.monic).trans v.2
  let e := ((plan U H).map_isIso ((plan U H).obj x ok) s.obj m).iso
  refine ⟨⟨ok,(E.iso i).trans (s.iso.trans e.symm)⟩, (rel_iff ..).mpr ?_⟩
  change _ = (_ ≫ₐ _ ≫ₐ e.inv) ≫ₐ e.hom
  rw [Mor.seq_assoc,Mor.seq_assoc,e.inv_hom,Mor.seq_aid]
  rfl

end Clasp

variable (U : UFrame I) {L : I → Type} (V : ∀ i, UFrame (L i))
    (W : UFrame J) (H : J → Heart) (π : ∀ i, L i → J)


structure Hook (X : (step W H).C) (x : ∀ i, (step (V i) (fun l => H (π i l))).C) (Y : ∀ j, (H j).C) (S : ∀ j, Sb (Y j)) where
  pin : Tack W H X Y S
  ok : I → Prop
  often : ∀ᶠ i in U.f, ok i
  row (i) : ok i → Tack (V i) _ (x i) (fun l => Y (π i l)) (fun l => S (π i l))

namespace Hook

variable {U V W H π} {X X' : (step W H).C} {x x' : ∀ i, (step (V i) (fun l => H (π i l))).C}
    {Y Y' : ∀ j, (H j).C} {S : ∀ j, Sb (Y j)} {S' : ∀ j, Sb (Y' j)}
    (tr : Truss U V W H π)
    (r : Hook U V W H π X x Y S) (s : Hook U V W H π X' x' Y' S')

lemma attach :
    ∃ (g : Clasp (H := fun i => step (V i) (fun l => H (π i l))) tr.E X x), ∃ t,
      g.Rel (tr.clasp _ r.pin.ok) r.pin.top t ∧
      ∀ i (h : r.ok i), t i = (r.row i h).top := by
  classical
  let a (i) := if h : r.ok i then (r.row i h).crest.hom else 0
  have m : ∀ᶠ i in U.f, (a i).IsIso :=
    r.often.mono fun i h => by dsimp [a]; rw [dite_eq_left h]; exact IsoA.hom_isIso _
  obtain ⟨g,h⟩ := (tr.clasp _ r.pin.ok_core).exists_reseat r.pin.crest m
  rw [← r.pin.crest_incl]
  refine ⟨g,_,h.seq (tr.rel _ _ _ r.pin.ok (fun j => (S j).incl)),fun i hi => ?_⟩
  dsimp only [a]
  rw [dite_eq_left hi]
  exact (r.row i hi).crest_incl

def clasp := (r.attach tr).choose

lemma rel {f : Mor X X'} {f' : ∀ i, Mor (x i) (x' i)} {g : ∀ j, Mor (Y j) (Y' j)}
    (flat : r.pin.Sq s.pin f g)
    (rows : ∀ᶠ i in U.f, ∀ h h',
      (r.row i h).Sq (s.row i h') (f' i) (fun l => g (π i l))) :
    (r.clasp tr).Rel (s.clasp tr) f f' := by
  obtain ⟨p,rp,pe⟩ := (r.attach tr).choose_spec
  obtain ⟨q,sq,qe⟩ := (s.attach tr).choose_spec
  refine sq.cancel (s.often.mono fun i h => by rw [qe i h]; exact Tack.single _) ?_
  rw [flat.top]
  refine (rp.seq (tr.rel _ _ _ _ g)).change ?_
  filter_upwards [rows,r.often,s.often] with i k h h'
  rw [pe i h,qe i h']
  exact (k h h').top

end Hook
end OAI.NumberTheory.Langlands.LatticeModifications.Heart
