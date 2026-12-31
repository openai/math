module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Portal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.BUP
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Price account bridges

From venue and book passages to wedge witnesses at any test price.
Also identifies two idioms for passing a functional to a BUP.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.Filter _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I}

namespace BUP

variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [ContinuousAdd G] [T2Space G] {q : ∀ i, (C i).Obj → G}

lemma Summable.functional_eq (h : K.Summable q) (v : K.Valid) :
    K.functional q = K.take q := by
  let := v.pre_stable
  have d := BUP.descends v.verdier.toFractions h.eventually h.bulk h.neg
  funext X
  obtain ⟨x,⟨e⟩⟩ := v.exists_rep X
  exact (tendsto_nhds_unique (d.tendsto_of_iso e) (h.tendsto v x)).trans
    ((h.isCharge v).iso e)

end BUP

open LatticeModifications Lab
namespace ArithmeticShtukas.Tyrol

variable {ι : Type} {L : Lab ι} {A B : Venue L} {d e : ℕ} {r : ℝ}
  {z : ι → ℂ}

lemma shows {f} (w : A.Passport B (.id _) r f)
    (a : A.P.Bench d) (b : B.P.Bench e) (hz : z ∈ L.tube) :
    f.Shows (A.P.price z) (B.P.price z) r :=
  w.shows a b hz (.self hz)

lemma capped {k : ℝ} {q : A.C.Obj → ℂ} (a : A.P.Bench d) (hz : z ∈ L.tube)
    (hk : 0 ≤ k) (c : IsCharge (C := A.C.triCat) q) (b : A.Funds z k q) :
    (A.P.price z).Capped q k := by
  refine ⟨c,hk,fun x => ?_⟩
  have t := b x
  rwa [a.fare_eq hz, Price.fare_m] at t

variable {D : I → Venue L} {P : Press (Catalog.family U D).C}
  {f : A.C ⟶ ((Catalog.family U D).print P).C}

abbrev portal (A : Venue L) (D : I → Venue L) {P : Press (Catalog.family U D).C}
    (f : A.C ⟶ ((Catalog.family U D).print P).C) :
    Wedge.Portal U A.C (fun i => (D i).C) :=
  ⟨_,f⟩

lemma fits [Price.InitialAPI] [BookLaw] (a : A.P.Bench d) (b : (Catalog.family U D).InPrint e P)
    (w : A.Passport ((Catalog.family U D).print P) (.id _) r f) (hz : z ∈ L.tube) :
    (portal A D f).Fits (A.P.price z) (fun i => (D i).P.price z) r := by
  refine ⟨b.family_matches hz,?_⟩
  have h := shows w a b.bench hz
  rw [b.family_price hz] at h
  exact h

end ArithmeticShtukas.Tyrol
end OAI.NumberTheory.Langlands
