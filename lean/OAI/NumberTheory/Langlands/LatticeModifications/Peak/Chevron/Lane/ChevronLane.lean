module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Chevron
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.BUP.Summable.BUPArrow
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Making a slot by delaying the raw evaluation

Source venue defers to the aperture route. The evaluation target
also defers, to its ray venue. Slot fares: a raw (possibly boundary)
quote at a point on each side, the target point interior after
deferral. For phase control, use a second quote that already lands
in the raw interior.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Chevron
open Podium DG Lab Venue _root_.CategoryTheory _root_.Filter

variable {ι κ ν : Type} {L : Lab ι}

structure Lane (M : Lab κ) (N : Lab ν) where
  V : Venue M
  path : Route ν κ
  ray : ℂ → ν → ℂ
  pay : V.C.Obj → ℂ

namespace Lane

variable {M : Lab κ} {N : Lab ν}
  (R : Lane M N) (P : Chevron L)

abbrev cat := R.V.deferCat N R.path
abbrev late := R.V.defer N R.path
abbrev delay := R.V.delay N R.path
abbrev price (z : ℂ) := R.late.P.price (R.ray z)
abbrev bill := R.V.late N R.path R.pay

structure Ready (k : ℝ) : Prop where
  license : R.V.License N R.path
  through : R.V.Through (R.path N.base) R.pay
  tube (z : ℂ) : 0 < z.im → R.ray z ∈ N.tube
  close (z : ℂ) : 0 < z.im → ∃ c, (R.price Complex.I).Close (R.price z) c
  capped : (R.price Complex.I).Capped R.bill k

structure Fair (s : Side) (a b : ℚ) (F : Enh P.W.C R.V.C) : Prop where
  pos : 0 < a
  middle : ∃ u ∈ M.tube, ∃ t ∈ L.ctube,
    ∀ X, R.V.P.fare u (F.ob X) = P.W.P.fare t X
  fare (z : ℂ) : 0 < z.im → ∀ X,
    R.V.P.fare (R.path (R.ray z)) (F.ob X) = P.W.P.fare (P.path (point P.K a b z)) X
  pay (X) : R.pay (F.ob X) = ev (P.panel s X) a b

def send (F : Enh P.W.C R.V.C) : P.late.C ⟶ R.late.C :=
  P.cat.bup.send R.cat.bup id (fun _ => DMap.mk F)

def slot (s : Side) (a b : ℚ) (F : Enh P.W.C R.V.C) : P.podium.Slot where
  side := s
  a := a
  b := b
  D := R.late.C
  eval := (R.send P F).rep
  price := R.price
  bill := R.bill

namespace Fair

variable {R P} {s : Side} {a b : ℚ} {F : Enh P.W.C R.V.C}

lemma quotes_mk {t u}
    (e : ∀ X, R.V.P.fare u (F.ob X) = P.W.P.fare t X) :
    P.W.P.Quotes R.V.P (DMap.mk F).obj t u 1 :=
  ⟨one_pos,fun X => by rw [R.V.P.fare_iso _ (DMap.objMk F X), e, one_smul]⟩

variable (f : R.Fair P s a b F)
include f

private lemma sent {z : ℂ} (hz : 0 < z.im) :
    P.cat.Send R.cat id (fun _ => DMap.mk F) (point P.K a b z) (R.ray z) 1 :=
  .of_quotes tendsto_id one_pos tendsto_const_nhds (Eventually.of_forall fun _ => mul_comm 1 1)
    (Eventually.of_forall fun _ => quotes_mk (R := R) (P := P) (f.fare z hz))

variable [BookLaw] [Price.InitialAPI] {η k : ℝ} (g : P.Right η) (r : R.Ready k)
include g r

lemma via :
    P.cat.bup.Via R.cat.bup id (fun _ => DMap.mk F) (R.send P F) := by
  obtain ⟨u,hu,t,ht,e⟩ := f.middle
  have hz : 0 < Complex.I.im := by simp
  exact (f.sent hz).via g.stock.inPrint r.license.stock.inPrint
    (point_mem _ _ _ hz) (r.tube _ hz)
    (.of_sends tendsto_id (Eventually.of_forall fun _ =>
      (quotes_mk e).coarse g.bench r.license.bench ht hu L.base_mem M.base_mem))

lemma square :
    P.delay ≫ R.send P F = DMap.mk F ≫ R.delay := by
  apply ((f.via g r).after (P.W.exec_delay _ _)).unique
  refine Eq.ndrec ((R.V.exec_delay _ _).pre (DMap.mk F))
    (motive := fun G => R.cat.bup.Exec G _) (funext fun _ => ?_)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma leased : P.Leased k (R.slot P s a b F) := by
  have d := r.license.stock.inPrint
  refine ⟨f.pos,fun _ hz => d.complete (r.tube _ hz), r.close, r.capped, ?_,?_⟩
  · intro X x i
    change Tendsto _ _ (nhds (R.bill ((R.send P F).obj X)))
    have eq : R.bill ((R.send P F).obj (P.cat.bup.ob x)) = R.bill ((R.send P F).obj X) :=
      (r.license.late r.through).isCharge.iso ((R.send P F).h.mapIso i)
    rw [← eq]
    refine ((r.through.defer.summable d).via d.valid (f.via g r) x).congr fun j => ?_
    exact (r.through.isCharge.iso (DMap.objMk F (x.1 j))).trans (f.pay _)
  · intro X z hz
    have u := r.tube z hz
    have e := ((f.sent hz).quotes g.stock.inPrint d (point_mem _ _ _ hz)
      (N.tube_subset_ctube u) (f.via g r)).fare X
    rw [one_smul, d.bench.fare_eq u] at e
    exact e

end Fair
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Chevron
