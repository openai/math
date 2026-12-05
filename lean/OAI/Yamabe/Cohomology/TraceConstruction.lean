module

public import OAI.Yamabe.Cohomology.Trace
import OAI.Yamabe.Cohomology.GysinCompatibility
import OAI.Yamabe.Cohomology.DimensionVanishing
import OAI.Yamabe.Cohomology.ConvexPullback

namespace OAI

/-!
## Construction of the trace

Atlas boxes meet the abstract local-generator hypotheses by the Euclidean
Thom computation and local generator compatibility. This supplies all the trace,
duality and Gysin results.
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Filter TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
variable {d : ℤ} (t : TraceAtlas d X)

private theorem oriented : t.Oriented where
  vanishesAbove := t.locDim.vanishesAbove
  basis x U hx := by
    obtain ⟨E, gE, mE, hE, o, f, hp⟩ := t.cover x
    obtain ⟨V, hxV, hV, ec, hc⟩ := (t.chart hp).box
      (inter_mem (U.isOpen.mem_nhds hx) (t.persist hp))
    let c : C(V,E) := ⟨_, ec.continuous⟩
    refine ⟨V, hxV, fun z hz => (hV hz).1, ?_⟩
    exact fundamental_of_chart (c := c) (f := f) (o := o)
      (fun _ => rfl) ec (fun z hz => (hV hz).2)
      (thom_unique_pull o c ec hc) (thom_move_pull o c ec hc)

/-- Trace normalization and vanishing on coboundaries. -/
public theorem tr_spec : t.IsTrace t.trace :=
  (oriented t).tr_spec

/-- Trace pairing detects compactly supported cohomology. -/
public theorem pd {n : ℤ} {a : cochainComplex X} (hn : (cochainComplex X).HasDegree n a)
    (hc : IsCompact (supp a)) (hz : (cochainComplex X).d a = 0)
    (h : ∀ b : cochainComplex X, (cochainComplex X).HasDegree (d - n) b → (cochainComplex X).d b = 0 → t.trace (b * a) = 0) :
    ∃ c : cochainComplex X, IsCompact (supp c) ∧ (cochainComplex X).d c = a :=
  (oriented t).pd hn hc hz h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Evaluation by signed point count. -/
public theorem tr_signed (f : C(X,E)) (o : LinearOrientation E) (y : E) (sgn : X → ℤˣ)
    (hf : (f ⁻¹' {y}).Finite)
    (hsign : ∀ x, f x = y → t.positive (sgn x • o) f x) :
    t.trace (cochainComplex.pull f (thom o y)) = ∑ x ∈ hf.toFinset, ((sgn x : ℤ) : ℚ) :=
  (tr_spec t).signed f o y sgn hf hsign

variable {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y] {d' : ℤ}

/-- Gysin compatibility, tangent first. We only need `i` to identify
with an open subset of the zero fiber (implicit in `ProductCharts`
and injectivity), and support conditions are relative to this fiber. -/
public theorem tr_gysin (u : TraceAtlas d' Y) (i : C(X,Y)) (g : C(Y,E)) (o : LinearOrientation E)
    (h : t.ProductCharts u i g o) (hi : Function.Injective i) (b : cochainComplex Y)
    (hz : Disjoint (supp ((cochainComplex Y).d b)) (g ⁻¹' {0}))
    (hc : IsCompact (supp b ∩ g ⁻¹' {0}))
    (hr : supp b ∩ g ⁻¹' {0} ⊆ range i) :
    u.trace (b * cochainComplex.pull g (thom o 0)) = t.trace (cochainComplex.pull i b) :=
  (oriented t).gysin (oriented u) h hi ⟨hz, hc, hr⟩

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

end OAI
