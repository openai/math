module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.GateStock.StockGate
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Flash.Dazzle

/-!
# Stamped tolerances for tiny gates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

/-- Uniform assay request. Use in an ordinary aperture activation to get a
latch, or with the larger stock (all seeds in a generating box in a face)
to read a bounded charge. -/
structure Spark where
  dim : ℕ
  spot : ℍ
  bound : ℝ
  meter : Meter
  cost : ℝ
  fee : ℝ
  tol : ℝ
  height : ℝ

variable [PricingAPI] {X : Dial}

/-- Fully satisfied request on homes. Can be checked even using shorter
homes, by the slit calculation. Note uniformity of tolerance; aperture
and static displacement are assumed smaller. -/
def Flash.Alight (L : Flash X) (q : Spark) (r : ℝ) (home : Set X.C.Obj) : Prop :=
  (∃ a b, a ≤ q.tol ∧ |b| ≤ q.tol ∧ L.Funded q.meter a b r) ∧
  ∃ (s : Sonar q.dim X) (_ : s.TruePrice)
     (W : Ac.{0}) (_ : Abel W) (_ : Measured W)
     (H : AF s.C.triCat.ac W),
    s.base.P.Zeroth H ∧
      ∀ v ∈ home, ∀ x : ℚ, q.height ≤ (x:ℝ) → L.Lit s H q.tol v x

structure Spark.Works (q : Spark) : Prop where
  pos : 0 < q.tol
  offer {X : Dial} {L : Flash X} {r : ℝ} {home} : L.Alight q r home →
    ∃ G, L.Processed G ∧
      let g := (L.pinion G).gate q.spot
      g.Fits q.spot q.fee ∧ g.Covers L.beta q.bound r q.cost ∧ g.Tiny (Homes home) q.fee


theorem Spark.obtain [PinionAPI] (d : ℕ) (z : ℍ) (b : ℝ) :
    ∃ k ≥ 1, ∀ (m : Meter), m.OK → ∀ η : ℝ, 0 < η → ∀ y,
      ∃ ε, Works ⟨d,z,b,m,k,η,ε,y⟩ := by
  obtain ⟨k,k1,c⟩ := PinionAPI.covers d z b
  refine ⟨k,k1,?_⟩
  intro m ok η pos y
  obtain ⟨_,tests,h⟩ := PinionAPI.assay d z y m ok
  obtain ⟨ε,ep,test⟩ := h pos
  refine ⟨ε,ep,?_⟩
  rintro X L r home ⟨⟨a,b',ha,hb,f⟩,s,t,W,_,_,H,read,lit⟩
  obtain ⟨G,p⟩ := L.process
  have v := p.valid f
  obtain ⟨fit,l⟩ := test t v ha hb
  refine ⟨G,p,fit,c t v (f.scans G),?_⟩
  rintro u _ ⟨hu,rfl⟩
  exact l u fun x hx => p.hit read (lit u hu x (tests x hx))

theorem Spark.Works.has {q : Spark} (w : q.Works) {L : Flash X} {r : ℝ} {home}
    (h : L.Alight q r home) :
    (GateStock.task home L.beta r).Has q.spot q.bound q.cost q.fee := by
  obtain ⟨_,_,f⟩ := w.offer h
  exact ⟨_,f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
