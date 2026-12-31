module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour.Fare

/-!
# The pair certified by a pulse
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {M : Type} {H : Heart} {Z : DGCat.{0}} {s : Scanner Z} {B : Bandstand s H}
variable [Serre.Available.{0}]

namespace Bandstand

variable {I : Type} {R : Machine I} {a : Tube s.high H R} {p p' : a.Pier M}
variable {J : Type} {S : Machine J} {b : Tube s.high H S} {q q' : b.Pier M}
variable {r u r' u' : Row M Z.Obj}
variable {d : Tube.Gate a b}

structure Tie (r u : Row M Z.Obj) (z : Tube.Pulse d p q)
    (f : B.Line r.src (a.rate p.v)) (g : B.Line u.src (b.rate q.v)) where
  iso : r.src ≅ u.src
  visa : r.Visa u iso.hom
  matches_fee : f.Matches g iso.hom z.iso.hom

variable {z : Tube.Pulse d p q} {z' : Tube.Pulse d p' q'}
variable {f : B.Line r.src (a.rate p.v)} {g : B.Line u.src (b.rate q.v)}
  {f' : B.Line r'.src (a.rate p'.v)} {g' : B.Line u'.src (b.rate q'.v)}

lemma Tie.recover (t : Tie r u z f g) (t' : Tie r' u' z' f' g')
    {i : r.src ⟶ r'.src} {j : u.src ⟶ u.src} {n : u.src ⟶ u'.src}
    {e : Shoot R p.v p'.v} {peg : Shoot S q.v q.v} {num : Shoot S q.v q'.v}

    (h : z.Move z' e peg num)
    (old : f.Matches f' i (a.stroke e))
    (loop : g.Matches g j (b.stroke peg)) (tip : g.Matches g' n (b.stroke num)) :
    IsIso j ∧ j ≫ t.iso.inv ≫ i ≫ t'.iso.hom = n :=
  Line.recover t.matches_fee t'.matches_fee old loop tip h

end Bandstand

namespace Tour

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}

variable {θ : (venue x U F m).C ⟶ Z} {a : Flute x U F m s.high H} (A : Tour B θ a)
variable {θ' : (venue x' U' F' m').C ⟶ Z} {b : Flute x' U' F' m' s.high H} (D : Tour B θ' b)

variable [GeneralizedBooleanAlgebra M] {Ω : M}
variable {p : a.tube.Pier M} {q : b.tube.Pier M}
  {r : Row M (venue x U F m).C.Obj}
  {u : Row M (venue x' U' F' m').C.Obj}
open Bandstand

attribute [local irreducible] DGCat.instCategoryObj

lemma tie {d : Tube.Gate a.tube b.tube} (bridge : A.Bridge D d)
    {P : Port (s := s) a p r} {Q : Port (s := s) b q u}
    (L : Pays Ω (r.map θ.h) p (P.line A)) (R : Pays Ω (u.map θ'.h) q (Q.line D))
    (z : Tube.Pulse d p q) :
    Nonempty (Tie (r.map θ.h) (u.map θ'.h) z (P.line A) (Q.line D)) := by
  have h := bridge.can (v := P.vertex) (w := Q.vertex) (i := z.iso) z.can
  have j := ((P.catches A).trans h).trans (Q.catches D).symm
  rw [Iso.refl_trans, show (Iso.refl (b.tube.rate q.v)).symm = Iso.refl _ from rfl, Iso.trans_refl] at j
  obtain ⟨f,h⟩ := j
  exact ⟨⟨f,L.visa R z _ h,h⟩⟩

end Tour

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
