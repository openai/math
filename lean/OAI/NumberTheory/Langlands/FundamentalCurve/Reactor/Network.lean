module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Junction
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.ST.SplitTests

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
open Entangle
open scoped Matrix.Norms.Elementwise
variable {L : Type} [CompleteLattice L] [Ranked L]
open MeasureTheory

/-- What is preserved of Launch in the limit lattice. -/
structure Network (c : Chart L (Fin 2)) (X Z : L) (b : Incidence L) (f : Flights L) : Prop where
  P (j) : b.P j ≤ Z
  R : b.R ≤ Z
  leG (j) : f.G j ≤ X ⊔ b.P j
  leH (k) : f.H k ≤ X ⊔ b.R
  le (k) : b.J k ≤ f.H k
  regG (j) : c.reg (f.G j)
  regH (k) : c.reg (f.H k)
  rkG (j) : rk (f.G j) = rk (b.P j)
  rkH (k) : rk (f.H k) = rk X + rk (b.J k)
  dG (j) : ∀ U ∈ tests (Fin 2), 0 ≤ c.d U (f.G j)
  dH (k) : ∀ U ∈ tests (Fin 2), 0 ≤ c.d U (f.H k)
  circuit {j k} : Edge j k → ∃ D, f.G j ≤ D ∧ f.H k ≤ D ∧ b.T j k ≤ D ∧
    rk D = rk (b.P j) + rk X + rk (b.J k)

variable {Ω : Type} [MeasurableSpace Ω]

/-- Data relating the core X to the earners [J,Y], via a correspondence H. -/
structure Correspondence (c : Chart L (Fin 2)) (X J Y H : L) : Prop where
  sep : Separate c X Y
  regJ : c.reg J
  regH : c.reg H
  sub : J ≤ Y
  lo : J ≤ H
  hi : H ≤ X ⊔ Y
  rkH : rk H = rk X + rk J
  rkY : rk Y = rk H

structure Exchange (σ : Bool) (μ : Measure Ω) (h : Ω → Pay)
    (c : Chart L (Fin 2)) (X J Y H : L) : Prop extends Correspondence c X J Y H where
  income : Income μ h c sub
  total (U) : c.d U Y = c.d U J + ∫ ω, h ω U ∂μ
  loA : c.d (A σ) J ≤ c.d (A σ) H
  loB : c.d (B σ) Y ≤ c.d (B σ) H

variable [CutOK L] {σ : Bool} {μ : Measure Ω} {h : Ω → Pay} {c : Chart L (Fin 2)}
  {X Z : L} {b : Incidence L} {f : Flights L}

lemma Network.exchange (n : Network c X Z b f)
    (sep : Separate c X Z) (r : rk X = μ.real Set.univ)
    (l : Landed σ μ h c b) :
    ∃ Y, Y ≤ Z ∧ Exchange σ μ h c X (b.J false) Y (f.H false) := by
  have edge {j k} (e : Edge j k) :
      ∃ Y, ∃ u : Landing μ h c b.R (b.P j) (b.J k) (b.T j k) Y,
        (j = false → k = false → Income μ h c u.le) ∧
        f.H k ≤ X ⊔ Y ∧ ∀ U ∈ tests (Fin 2),
          c.d U (f.H k) - c.d U (b.J k) =
            c.d U (f.G j) - c.d U (b.P j) + ∫ ω, h ω U ∂μ := by
    obtain ⟨Y,u,t⟩ := l.edge e
    obtain ⟨D,dG,dH,dT,d⟩ := n.circuit e
    exact ⟨Y,u,t,u.junction sep r (n.P j) n.R (disjoint_iff.mpr (l.disjoint j)) (l.regP j)
      (n.leG j) (n.leH k) (n.regG j) (n.regH k) (n.rkG j) (n.rkH k)
      dG dH dT d⟩
  obtain ⟨Y,u,t,y,e⟩ := edge (show Edge false false from .inl rfl)
  have w := u.leR.trans n.R
  refine ⟨Y,w,⟨⟨sep.shrink w u.regY,l.regJ _,n.regH _,u.le,n.le _,y,n.rkH _,
    by rw [u.rkY,n.rkH,r,add_comm]⟩,t rfl rfl,u.total,?_,?_⟩⟩
  · have a (k) : c.d (minus σ k) (b.J false) ≤ c.d (minus σ k) (f.H false) := by
      obtain ⟨_,_,_,_,e'⟩ := edge (show Edge false k from .inl rfl)
      have hk := ST.minus0 σ k
      linarith [e _ hk,e' _ hk,n.dH k _ hk,l.costJ k]
    rw [← ST.minus_sum,Chart.d,Chart.d,map_add,map_add]
    exact add_le_add (a _) (a _)
  · have a (j) : c.d (plus σ j) Y ≤ c.d (plus σ j) (f.H false) := by
      obtain ⟨_,_,_,_,e'⟩ := edge (show Edge j false from .inr rfl)
      have hj := ST.plus0 σ j
      rw [u.total]
      linarith [e' _ hj,n.dG j _ hj,l.costP j]
    rw [← ST.plus_sum,Chart.d,Chart.d,map_add,map_add]
    exact add_le_add (a _) (a _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
