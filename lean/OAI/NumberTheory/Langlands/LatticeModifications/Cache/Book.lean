module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Bandstand.Lines
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Recording cuts of a fee and crossing
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory DG Filter Freight
open scoped Ac

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

namespace Row

variable {C : Type} [SmallCategory C] {H : Heart}

omit [GeneralizedBooleanAlgebra M] in
lemma Visa.of_comp {r q u : Row M C}
    {f : r.src ⟶ q.src} {g : q.src ⟶ u.src}
    (h : r.Visa u (f ≫ g)) (k : q.Visa u g) : r.Visa q f := by
  have := k.isIso
  simpa using h.comp (k.inv (CategoryTheory.inv g) (IsIso.hom_inv_id _))

/-- A row is a realized assembly at specified source. -/
def Record (H : Heart) (Ω : M) (r : Row M C) (P : H.C ⥤ C) {x : H.C} (k : M → Sb x)
    (f : r.src ⟶ P.obj x) : Prop :=
  ∃ y μ, ∃ (cash : M → Mor x y), Assembly Ω k μ cash ∧
    r.Visa ((Row.mk x y cash).map P) f



private lemma match_assembly {A : Ac.{0}} [Abel A] [Measured A] [LengthComplete A]
    {r q : Row M A} {k : M → Sb r.src} {l : M → Sb q.src} {μ ν}
    (h : Assembly Ω k μ r.cash) (g : Assembly Ω l ν q.cash) (i : r.src ≅ q.src)
    (eq : ∀ a, Mor.push i.hom (k a) = l a) :
    r.Visa q i.hom := by
  let e : IsoA r.src q.src := ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩
  have ht (a) : e.hom.push (k a) ≤ l a := (eq a).le
  have hs (a) : e.inv.push (l a) ≤ k a := by
    rw [← e.pull_eq_push, ← show e.hom.push (k a) = l a from eq a, e.hom_monic.pull_push]
  let j : IsoA r.tgt q.tgt := ⟨
    act _ _ e.hom, act _ _ e.inv,
    (h.act_seq g h ht hs).symm.trans (by simp [h.act_id]),
    (g.act_seq h g hs ht).symm.trans (by simp [g.act_id])⟩
  exact ⟨isoMk i ⟨j.hom,j.inv,j.3,j.4⟩ (h.comm g ht),rfl⟩



lemma Record.visa [LengthComplete H.C] {r q : Row M C} {P : H.C ⥤ C}
    {x y : H.C} {k : M → Sb x} {l : M → Sb y} {f : r.src ⟶ P.obj x}
    {g : q.src ⟶ P.obj y}
    (a : Record H Ω r P k f) (b : Record H Ω q P l g)
    (i : x ⟶ y) (iso : IsIso i) (eq : ∀ z, Mor.push i (k z) = l z)
    (e : r.src ⟶ q.src)
    (comm : e ≫ g = f ≫ P.map i) : r.Visa q e := by
  obtain ⟨_,_,c,h,u⟩ := a
  obtain ⟨_,_,d,k,v⟩ := b
  refine Visa.of_comp ?_ v
  rw [comm]
  exact u.comp ((match_assembly (r := ⟨_,_,c⟩) (q := ⟨_,_,d⟩) h k (asIso i) eq).map P)

end Row


namespace Bandstand

variable {Z : DGCat.{0}} {s : Scanner Z} {H : Heart} {B : Bandstand s H}
variable {x y : Germs s.high H.C}

def Album (B : Bandstand s H) (Ω : M) (r : Row M Z.Obj) (k : ∀ t, M → Sb (x.obj t))
    (f : (gaze s).obj r.src ⟶ B.song.obj x) : Prop :=
  ∀ᶠ t in s.high, Row.Record H Ω (r.map (s.read t)) B.print (k t) (Germs.rep f t)

attribute [local irreducible] DGCat.instCategoryObj

lemma Album.visa {r q : Row M Z.Obj} {k : ∀ t, M → Sb (x.obj t)} {l : ∀ t, M → Sb (y.obj t)}
    {f : (gaze s).obj r.src ⟶ B.song.obj x} {g : (gaze s).obj q.src ⟶ B.song.obj y}
    (a : B.Album Ω r k f) (b : B.Album Ω q l g)
    (fr : s.Fat Ω r) (fq : s.Fat Ω q)
    (i : x ≅ y)
    (eq : ∀ᶠ t in s.high, ∀ z, Mor.push (Germs.rep i.hom t) (k t z) = l t z)
    (e : r.src ⟶ q.src)
    (comm : (gaze s).map e ≫ g = f ≫ B.song.map i.hom) :
    r.Visa q e := by
  have := B.complete
  apply B.good.visa fr fq

  filter_upwards [a,b,Germs.rep_iso i,eq,Germs.rep_comp ((gaze s).map e) g,
    Germs.rep_comp f (B.song.map i.hom), Germs.rep_lift (l := s.high) s.read e,
    Germs.rep_post (fun _ => B.print) i.hom] with t u v h p m n l r
  apply u.visa v _ h p
  rw [comm,l] at m
  rw [r] at n
  exact m.symm.trans n


open PIT

variable [Serre.Available.{0}]
variable {I : Type} {R : Machine I} {a : Tube s.high H R} {p : a.Pier M}
variable {J : Type} {S : Machine J} {b : Tube s.high H S} {q : b.Pier M}

/-- Row over Z pays a pier, on all high ticks. -/
structure Pays (Ω : M) (r : Row M Z.Obj) (p : a.Pier M)
    (f : B.Line r.src (a.rate p.v)) : Prop where
  fat : s.Fat Ω r
  album : B.Album Ω r p.cut (f.hom ≫ B.song.map (a.send p.enter))

lemma Pays.visa
    {r u : Row M Z.Obj} {f : B.Line r.src (a.rate p.v)} {g : B.Line u.src (b.rate q.v)}
    (l : Pays Ω r p f) (n : Pays Ω u q g)
    {d : Tube.Gate a b} (z : Tube.Pulse d p q)
    (e : r.src ⟶ u.src) (h : f.Matches g e z.iso.hom) :
    r.Visa u e := by
  apply l.album.visa n.album l.fat n.fat z.joint z.earns
  rw [← Category.assoc,h,Category.assoc,Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, z.entry]

end Bandstand

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
