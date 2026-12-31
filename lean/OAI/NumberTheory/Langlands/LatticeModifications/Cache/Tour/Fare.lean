module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour.Catch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause

/-!
# Reading a vouchered fare
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand


variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {H : Heart} {Z : DGCat.{0}} {s : Scanner Z} {B : Bandstand s H}
variable {θ : (venue x U F m).C ⟶ Z} {a : Flute x U F m s.high H} (A : Tour B θ a)
variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
open Bandstand

/-- Voucher identification of the source, as an entry to a pier. -/
structure Port (a : Flute x U F m s.high H)
    (p : a.tube.Pier M) (r : Row M (venue x U F m).C.Obj) where
  here : (x.garden U F m).Grown p.v
  iso : r.src ≅ (posGen x U F m).obj ⟨p.v,here⟩

namespace Port

variable {p : a.tube.Pier M} {r : Row M (venue x U F m).C.Obj}
variable (P : Port (s := s) a p r)

abbrev vertex : (net x U F m).Obj := ⟨p.v,P.here⟩

def line : B.Line (θ.h.obj r.src) (a.tube.rate p.v) :=
  (A.line P.vertex).steps (θ.h.mapIso P.iso)


omit [GeneralizedBooleanAlgebra M] in
lemma catches :
    (P.line A).Catches (A.line P.vertex) (Iso.refl _) :=
  Line.catches_steps ..

/-- Explicit fare to the joint (pier goal) in the blended mint. -/
abbrev fare (t : s.Pt)
    (h : (bill x U F m).roll.live (Stand.vertex P.vertex) (a.tick t)) :
    (s.read t).obj (θ.h.obj r.src) ⟶
    (B.blend a).up.obj (meal U (x.lamp m) (p.goal t)) :=
  (s.read t).map (θ.h.map P.iso.hom) ≫
    (A.calib (v := P.vertex) t h).hom ≫
    (B.blend a).up.map (mealMap U (x.lamp m) (p.enter t))

attribute [local irreducible] DGCat.instCategoryObj

omit [GeneralizedBooleanAlgebra M] in
lemma rep_fare :
    ∀ᶠ t in s.high, ∀ h,
    Germs.rep ((P.line A).hom ≫ B.song.map (a.tube.send p.enter)) t = P.fare A t h := by
  change ∀ᶠ t in s.high, ∀ h, Germs.rep
    (((gaze s).map (θ.h.map P.iso.hom) ≫ (A.line P.vertex).hom) ≫
      B.song.map (a.tube.send p.enter)) t = P.fare A t h
  simp only [Category.assoc]

  have fee : ∀ᶠ t in s.high, Germs.rep (a.tube.send p.enter) t =
      a.via.map (mealMap U (x.lamp m) (p.enter t)) :=
    Germs.rep_of _
  filter_upwards [Germs.rep_comp ((gaze s).map (θ.h.map P.iso.hom))
      ((A.line P.vertex).hom ≫ B.song.map (a.tube.send p.enter)),
    Germs.rep_lift (l := s.high) s.read (θ.h.map P.iso.hom),
    Germs.rep_comp (A.line P.vertex).hom (B.song.map (a.tube.send p.enter)),
    A.rep_line P.vertex, Germs.rep_post (fun _ => B.print) (a.tube.send p.enter), fee]
    with t b c d e f g h
  rw [b,c,d,e h,f,g]
  rfl



/-- Voucher evaluation about a pier, at this tick and revenue length. -/
def Honor (Ω : M) (t : s.Pt) (cost : ℝ) : Prop :=
  ∃ h y μ, ∃ cash : M → Mor (meal U (x.lamp m) (p.goal t)) y,
    Assembly Ω (p.k t) μ cash ∧ len (coeff x U m).C y = cost ∧
    ((r.map θ.h).map (s.read t)).Visa
      ((Row.mk _ y cash).map (B.blend a).up) (P.fare A t h)

lemma honor {t} {r₀ : Recipe U (x.lamp m) M} {ℓ : Qty}
    (h : Earns x U m F r₀ Ω r _ P.iso.hom (a.tick t) ℓ (p.goal t) (p.enter t))
    {μ} (d : Assembly Ω (p.k t) μ (due x U m r₀ Ω ℓ (p.goal t)).cash) :
    P.Honor A Ω t (len (coeff x U m).C (due x U m r₀ Ω ℓ (p.goal t)).tgt) := by
  obtain ⟨u,b⟩ := h
  obtain ⟨i,e⟩ := b _ A.good A.draw
  refine ⟨u,_,_,_,d,rfl, (r.moveIso (A.peer t)) ≪≫ i,?_⟩
  change (A.peer t).hom.app _ ≫ i.hom.src = _
  rw [e,← NatTrans.naturality_assoc]
  rw [← Category.assoc ((A.peer t).hom.app _)]
  rfl


/-- Rich recorded row at the asserted cost. -/
structure Played (Ω : M) (cost : s.Pt → ℝ) : Prop where
  pays : Pays Ω (r.map θ.h) p (P.line A)
  size : ∀ᶠ t in s.high,
    s.L.price.mass ((s.read t).obj (θ.h.obj r.tgt)) = cost t

lemma played (complete : LengthComplete (coeff x U m).C) {cost : s.Pt → ℝ}
    (z : ∀ᶠ t in s.high, P.Honor A Ω t (cost t)) :
    P.Played A Ω cost := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · filter_upwards [z] with t ht
    obtain ⟨h,y,_,c,k,_,i,_⟩ := ht
    exact ⟨_,_,_,⟨_,y,c⟩,A.good,complete,⟨_,_,k⟩,⟨i.symm⟩⟩
  · filter_upwards [z,P.rep_fare A] with t ht e
    obtain ⟨h,y,_,c,k,_,v⟩ := ht
    rw [e h]
    exact ⟨a.via y,_,fun i => a.via.map (c i), Pair.scale_assembly k A.scales,v⟩
  · filter_upwards [z] with t ht
    obtain ⟨_,y,_,_,_,h,i,_⟩ := ht
    exact (s.L.price.mass_iso (Row.tgtIso i)).trans ((A.good.mass y).trans ((one_mul _).trans h))

end Port


attribute [local irreducible] DGCat.instCategoryObj

lemma match_stroke (fix : Tracks x U F m) {v w : (net x U F m).Obj} (e : (net x U F m).edge v w) :
    (A.line v).Matches (A.line w)
      (θ.h.map ((posGen x U F m).map e)) (a.tube.stroke e.shoot) := by
  rw [← reads_iff]
  have l : ∀ᶠ t in s.high, Germs.rep (a.tube.stroke e.shoot) t =
      a.via.map (mealMap U (x.lamp m)
        ((e.shoot.tape.wl (bill x U F m).stamp.batch).wr (a.tick t).val.box)) :=
    Germs.rep_of _
  filter_upwards [l] with t lt h k
  erw [lt,← fix e _ h k]
  have z : (see x U F m (B.blend a) (a.tick t)).map ((posGen x U F m).map e) ≫
      (take A.draw _ _ k).hom = (take A.draw _ _ h).hom ≫
        (B.blend a).up.map ((bill x U F m).roll.stroke (strokeEdge e) (a.tick t)) :=
    A.draw.naturality (strokeEdge e) (a.tick t) h k
  simp only [calib]
  erw [← Functor.comp_map, (A.peer t).hom.naturality_assoc ((posGen x U F m).map e),z,Category.assoc]
  rfl


omit [GeneralizedBooleanAlgebra M] in
lemma Port.match_stroke (fix : Tracks x U F m)
    {p q : a.tube.Pier M} {r u : Row M (venue x U F m).C.Obj}
    (P : Port (s := s) a p r) (Q : Port (s := s) a q u)
    (f : r.src ⟶ u.src) (e : (net x U F m).edge P.vertex Q.vertex)
    (eq : f ≫ Q.iso.hom = P.iso.hom ≫ (posGen x U F m).map e) :
    (P.line A).Matches (Q.line A) (θ.h.map f) (a.tube.stroke e.shoot) := by
  exact Line.Matches.of_square
    ((A.line P.vertex).match_steps (θ.h.mapIso P.iso))
    ((A.line Q.vertex).match_steps (θ.h.mapIso Q.iso))
    (A.match_stroke fix e)
    (by rw [Functor.mapIso_hom,Functor.mapIso_hom,
         ← Functor.map_comp, ← Functor.map_comp, eq])

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour
