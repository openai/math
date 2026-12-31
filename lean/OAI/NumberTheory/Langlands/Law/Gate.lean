module

public import OAI.NumberTheory.Langlands.Law.Basic
public import OAI.NumberTheory.Langlands.Law.Tri
public import OAI.NumberTheory.Langlands.Collage
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Gate

A gate is a collage when the left leg of the span is identity.
Right inclusion is reflective with unit given by the gates.
Left inclusion is reflective with the whole right side sent to zero.
Arrows in the gate have a triangular normal form.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C D A B : Ac.{0}}
variable (X : AF C D)

abbrev Gate := Collage.cat (AF.id C) X

namespace Gate

abbrev L : AF C (Gate X) := Collage.left _ _
abbrev R : AF D (Gate X) := Collage.right _ _
abbrev edge (u : C) : Mor (L X u) (R X (X u)) := Collage.edge _ _ _

variable {X}

abbrev eval (P : AF C A) (Q : AF D A) (t : AT P (X.seq Q)) : AF (Gate X) A :=
  Collage.lift P Q t

theorem eval_left (P : AF C A) (Q : AF D A) (t : AT P (X.seq Q)) :
    (L X).seq (eval P Q t) = P := rfl

theorem eval_right (P : AF C A) (Q : AF D A) (t : AT P (X.seq Q)) :
    (R X).seq (eval P Q t) = Q := rfl

theorem eval_edge (P : AF C A) (Q : AF D A) (t : AT P (X.seq Q)) (u) :
    (eval P Q t).map (edge X u) = t.app u := rfl

variable (X)

private def zeroAF (A B : Ac) : AF A B where
  obj _ := 0
  map _ := 0
  map_add _ _ := (add_zero _).symm
  map_seq _ _ := (Mor.zero_seq ..).symm
  map_aid _ := (Mor.aid_zero _).symm

@[instance_reducible]
private def left : AF (Gate X) C := eval (.id C) (zeroAF ..) 0
@[instance_reducible]
private def right : AF (Gate X) D := eval X (.id D) (.id _)

private def unitL : AT (.id _) ((left X).seq (L X)) :=
  Collage.glue _ _ (AT.id (L X)) 0 (by
    intro u
    change _ ≫ₐ (0 : Mor _ (L X 0)) = aid (L X u) ≫ₐ (L X).map 0
    rw [Mor.seq_zero,Mor.aid_seq,AF.map_zero])

private def unitR : AT (.id _) ((right X).seq (R X)) :=
  Collage.glue _ _ (Collage.join (.id C) X) (AT.id (R X)) (by
    intro u
    change edge X u ≫ₐ aid _ = edge X u ≫ₐ (R X).map (aid (X u))
    rw [AF.map_aid])

variable {X}

theorem ll {u u' : C} (a : Mor (L X u) (L X u')) : ∃ f, a = (L X).map f := by
  have h : a ≫ₐ aid _ = aid (L X u) ≫ₐ (L X).map ((left X).map a) :=
    (unitL X).natural a
  rw [Mor.seq_aid,Mor.aid_seq] at h
  exact ⟨_,h⟩

theorem rr {v v' : D} (a : Mor (R X v) (R X v')) : ∃ f, a = (R X).map f := by
  have h : a ≫ₐ aid _ = aid (R X v) ≫ₐ (R X).map ((right X).map a) :=
    (unitR X).natural a
  rw [Mor.seq_aid,Mor.aid_seq] at h
  exact ⟨_,h⟩

theorem lr {u : C} {v : D} (a : Mor (L X u) (R X v)) :
    ∃ f, a = edge X u ≫ₐ (R X).map f := by
  have h : a ≫ₐ aid _ = edge X u ≫ₐ (R X).map ((right X).map a) :=
    (unitR X).natural a
  rw [Mor.seq_aid] at h
  exact ⟨_,h⟩

theorem rl {u : C} {v : D} (a : Mor (R X v) (L X u)) : a = 0 := by
  have h : a ≫ₐ aid _ = 0 ≫ₐ (L X).map ((left X).map a) :=
    (unitL X).natural a
  rwa [Mor.seq_aid,Mor.zero_seq] at h

theorem normal {u u' : C} {v v' : D}
    (a : Mor (bip (L X u) (R X v)) (bip (L X u') (R X v'))) :
    ∃ f h g, a = tri ((L X).map f) (edge X u ≫ₐ (R X).map h) ((R X).map g) := by
  obtain ⟨f,hf⟩ := ll (bip.inl ≫ₐ a ≫ₐ bip.fst)
  obtain ⟨h,hh⟩ := lr (bip.inl ≫ₐ a ≫ₐ bip.snd)
  obtain ⟨g,hg⟩ := rr (bip.inr ≫ₐ a ≫ₐ bip.snd)
  refine ⟨f,h,g,bip.ext_in (bip.ext_out ?_ ?_) (bip.ext_out ?_ ?_)⟩
  · rw [tri.fst,bip.inl_fst_seq,hf]
  · rw [tri.fst,bip.inr_fst_seq]; exact rl _
  · rw [tri.snd,bip.inl_desc,hh]
  · rw [tri.snd,bip.inr_desc,hg]

structure Station (x : Gate X) where
  l : C
  r : D
  iso : IsoA x (bip (L X l) (R X r))

theorem station (x : Gate X) : Nonempty (Station x) :=
  let ⟨l,r,⟨i⟩⟩ := Collage.span x
  ⟨⟨l,r,i⟩⟩

variable {ι : Type}

structure Form (p : Fmt (Gate X) ι) where
  s : Station p.src
  t : Station p.tgt
  f : ι → Mor s.l t.l
  h : ι → Mor (X s.l) t.r
  g : ι → Mor s.r t.r
  eq : ∀ i, p.arr i ≫ₐ t.iso.hom =
    s.iso.hom ≫ₐ tri ((L X).map (f i)) (edge X s.l ≫ₐ (R X).map (h i)) ((R X).map (g i))

theorem form (p : Fmt (Gate X) ι) : Nonempty (Form p) := by
  obtain ⟨s⟩ := station p.src
  obtain ⟨t⟩ := station p.tgt
  choose f h g e using fun i => normal (s.iso.inv ≫ₐ p.arr i ≫ₐ t.iso.hom)
  exact ⟨⟨s,t,f,h,g,fun i => by rw [← e,IsoA.hom_inv_seq]⟩⟩


def Station.read {x : Gate X} (s : Station x) (F : AF (Gate X) A) :
    IsoA (F x) (bip (F (L X s.l)) (F (R X s.r))) :=
  (F.iso s.iso).trans (F.bipIso ..)

theorem Station.nat {x : Gate X} (s : Station x)
    {F H : AF (Gate X) A} (u : AT F H) :
    u.app x ≫ₐ (s.read H).hom =
      (s.read F).hom ≫ₐ bip.map (u.app (L X s.l)) (u.app (R X s.r)) := by
  simp only [read,IsoA.trans_hom,AF.iso_hom,Mor.seq_assoc]
  rw [← u.natural_seq, u.app_bip]

end Gate

namespace tri

variable {W T U V T' V' : A}

theorem post (f : Mor W T) (h : Mor W V) (g : Mor U V)
    (a : Mor T T') (b : Mor V V') :
    tri f h g ≫ₐ bip.map a b = tri (f ≫ₐ a) (h ≫ₐ b) (g ≫ₐ b) := by
  apply bip.ext_in
  · rw [Mor.seq_assoc,bip.map_fst,← Mor.seq_assoc,fst,fst,Mor.seq_assoc]
  · rw [Mor.seq_assoc,bip.map_snd,← Mor.seq_assoc,snd,snd,bip.desc_seq]

theorem sum {ι : Type} [Fintype ι] (f : ι → Mor W T) (h : ι → Mor W V)
    (g : ι → Mor U V) :
    tri (∑ i, f i) (∑ i, h i) (∑ i, g i) = ∑ i, tri (f i) (h i) (g i) := by
  apply bip.ext_in
  · simp only [Mor.sum_seq,fst,Mor.seq_sum]
  · simp only [Mor.sum_seq,snd]
    exact bip.ext_out (by simp [Mor.seq_sum]) (by simp [Mor.seq_sum])

end tri

namespace Gate.Form

variable {X} {ι : Type} {p : Fmt (Gate X) ι} (c : Form p)

theorem map (F : AF (Gate X) A) (i : ι) :
    F.map (p.arr i) ≫ₐ (c.t.read F).hom =
      (c.s.read F).hom ≫ₐ tri (F.map ((L X).map (c.f i)))
        (F.map (edge X _) ≫ₐ F.map ((R X).map (c.h i))) (F.map ((R X).map (c.g i))) := by
  simp only [Station.read,IsoA.trans_hom,AF.iso_hom]
  rw [← Mor.seq_assoc,← F.map_seq,c.eq,F.map_seq,
    Mor.seq_assoc,tri.map,F.map_seq,Mor.seq_assoc]

variable (F : BiAF (Gate X) B A)

theorem map_both (i : ι) {x y : B} (z : Mor x y) :
    F.map (p.arr i) z ≫ₐ (c.t.read (F.right y)).hom =
      (c.s.read (F.right x)).hom ≫ₐ tri (F.map ((L X).map (c.f i)) z)
        (F.map (edge X _) (aid x) ≫ₐ F.map ((R X).map (c.h i)) z)
        (F.map ((R X).map (c.g i)) z) := by
  have eq {a b} (g : Mor a b) :
      (F.right x).map g ≫ₐ (F.rightAT z).app b = F.map g z := by
    have e := F.map_seq g (aid b) (aid x) z
    rw [Mor.seq_aid,Mor.aid_seq] at e
    exact e.symm
  rw [← eq,Mor.seq_assoc,c.t.nat,← Mor.seq_assoc,c.map,Mor.seq_assoc,tri.post,
    Mor.seq_assoc,eq,eq,eq]
  rfl


@[instance_reducible] def red : Fmt C ι := ⟨_,_,c.f⟩
@[instance_reducible] def blue : Fmt D ι := ⟨_,_,c.g⟩
@[instance_reducible] def bridge : Fmt D ι := ⟨_,_,c.h⟩

variable [Fintype ι] (q : Fmt B ι)

abbrev bridgeEval :=
  F.map (edge X c.s.l) (aid q.src) ≫ₐ
    Fmt.pair (F.pre (R X) (.id B)) c.bridge q

theorem read :
    Fmt.pair F p q ≫ₐ (c.t.read (F.right q.tgt)).hom =
      (c.s.read (F.right q.src)).hom ≫ₐ tri (Fmt.pair (F.pre (L X) (.id B)) c.red q)
        (c.bridgeEval F q) (Fmt.pair (F.pre (R X) (.id B)) c.blue q) := by
  unfold bridgeEval Fmt.pair
  rw [Mor.sum_seq,Mor.seq_sum,tri.sum,Mor.seq_sum]
  exact Finset.sum_congr rfl fun i _ => c.map_both ..

variable [Abel A] [Measured A]

theorem rank :
    (len A).rk (Fmt.pair F p q) = (len A).rk (tri (Fmt.pair (F.pre (L X) (.id B)) c.red q)
      (c.bridgeEval F q) (Fmt.pair (F.pre (R X) (.id B)) c.blue q)) := by
  rw [← (len A).rk_seq_monic _ (c.t.read (F.right q.tgt)).hom_monic,c.read,
    Length.rk_epic_seq _ (IsoA.hom_epic _)]

end Gate.Form

end OAI.NumberTheory.Langlands.Law
