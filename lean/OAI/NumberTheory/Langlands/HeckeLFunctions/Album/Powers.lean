module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Sound
public import OAI.NumberTheory.Langlands.Harmonic.Criterion

/-!
# The powers theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift CompactlySupported

variable {k : Type} [Field k] [Points k] {G : Ground} {H : Harmonic G.K}
  (A : Album k G H)
  {P Q : Permission G.Z} (d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ)

open Schatten
attribute [local instance] InnerProductSpace.complexToReal

/-- thm:powers and cor:criterion. Uses the natural lifts / comparisons specified
in `Album` (hence the `Leaf.Transports` theorems apply to all substitutions). -/
structure Powers : Prop where
  omega : HaveOmega k
  divisor : G.DivPull
  sound (P : Permission G.Z) : Setup.Leaf.Sound (A.ready P) (wtT H.quat) (wtP H d₀ P)
  pairing (P : Permission G.Z) (p) :
    (∃ t, (A.ready P).product t = (A.ready P).cycle p) ↔
      ∀ i, IsTraceClass (graphOpR H (p.2 i))
  graph (P : Permission G.Z) (i) (b : CcOn (P.perm i)) :
    (∃ t, (A.ready P).product t = (A.ready P).cycle (P.graph G.Pt i b)) ↔
      IsTraceClass (graphOpR H b)

/-- Liftability on the domain defined by weight zero. -/
def Attains : Prop :=
  ∀ P t p, wtT H.quat t = wtP H d₀ P p → (t,p) ∈ (A.leaf P).domain

lemma tunable (H : Harmonic G.K) (tc : H.TensorCriterion) (ap : H.Approximable) :
    Setup.Tunable (V := P.Dvs G.Pt) (wtT H.quat) (wtP H d₀ P) := by
  intro p
  obtain ⟨c,a,t,hc,ha,ht,h⟩ := tc.approx d₀ P ap p
  exact ⟨c,hc,a,ha,fun i => ⟨_,ht i⟩,h⟩

lemma powers_of [G.DivPull] [HaveOmega k]
    (chart : ∀ P, (A.U P).ext.Chart (A.U P).star (A.X P))
    (tight : ∀ P, (A.U P).ext.Tight (A.U P).star)
    (det : ∀ P, (A.U P).Detective (A.X P)
      ((A.leaf P).forms.restrictScalars ℝ) (wtT H.quat))
    (tc : H.TensorCriterion) (ap : H.Approximable)
    (attain : A.Attains d₀) : A.Powers d₀ :=
  have h P := ((A.ready P).match_weights (chart P) (det P) (tunable d₀ H tc ap)
    (attain P)).sound (A.ready P) (chart P) (tight P) (det P)
  { omega := inferInstance
    divisor := inferInstance
    sound := h
    pairing := fun P p =>
      (exists_congr (fun t => (h P).product_iff t p)).trans (tc.matching d₀ P p)
    graph := fun P i b =>
      (exists_congr (fun t => (h P).product_iff t _)).trans (tc.matching_graph d₀ P i b) }

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
