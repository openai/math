module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WallTest.Sample
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Unfolding patrols onto bounded pieces (general label spaces)

A supplement on how to read `WallTest.HasList`. Fix a transversal
of the transport quotient for each template, once and for all.
Now a list on an event `S` is transported along exactly these arrows,
jumping back to a label if and only if the label moved forward belongs
to `S`. Over any bounded piece there are only finitely many such lists,
constant on their respective plaques; we test at every label, not a.e.
The cost rule, made explicit here as well, is:

* Integrate number of trials over the labels at **one** station in the orbit.
* Divide by volume of the stabilizer of the station, as it represents
  one coset for that subgroup.
* Sum over templates.

Compare `PatrolAtlas` for a more concrete interpretation, with fully
equivariant transport of lists on archimedean plaques.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Set MulOpposite

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {P : Plaques J D} {X : Type} [SMul J X]

/-- Testing whether `Z` can serve as a bounded region. For `Strings`,
sufficient that the endpoint lattices in reduction are bounded. -/
def BoundedPiece (J : Type) [TopologicalSpace J] [SMul J X] (Z : Set X) : Prop :=
  ∀ x : X, ∃ C : Set J, IsCompact C ∧ ∀ g : J, g • x ∈ Z → g ∈ C

abbrev Station (A : Patrol P X) (i : A.Root) := J ⧸ (A.plaque i).K

/-- Representatives, i.e. a choice of marking to use at each station. -/
structure Assign (A : Patrol P X) where
  rep (i : A.Root) : Station A i → J
  ok (i s) : QuotientGroup.mk (rep i s) = s

namespace Assign

variable {A : Patrol P X} (R : Assign A)

omit [SMul J X] in
instance : Nonempty (Assign A) :=
  ⟨⟨fun _ s => (QuotientGroup.mk_surjective s).choose,
    fun _ s => (QuotientGroup.mk_surjective s).choose_spec⟩⟩

/-- Event of labels on which we take the trial list of station `s`. -/
def event (i : A.Root) (s : Station A i) : Set D :=
  (op (R.rep i s) • ·) ⁻¹' (A.plaque i).S

/-- Trial list at the station. -/
def post (i : A.Root) (s : Station A i) (x : A.trial i) : X :=
  R.rep i s • (x : X)

/-- Integrated trial count at one station. -/
def tally (i : A.Root) (s : Station A i) : ℝ :=
  (A.trial i).card * P.μ (R.event i s)

/-- All offered trial centers at a label. -/
def offers (a : D) : Set X :=
  { y | ∃ i s, a ∈ R.event i s ∧ y ∈ range (R.post i s) }

/-- All stations on a piece: restricting their lists to this piece,
we can ignore all other stations. -/
def seen (i : A.Root) (Z : Set X) : Set (Station A i) :=
  { s | ∃ x, R.post i s x ∈ Z }

omit [SMul J X] in
lemma large (i s) : R.event i s ∈ P.large := P.trans (A.plaque i).large _

lemma seen_finite [IsTopologicalGroup J] (i) {Z : Set X}
    (h : BoundedPiece J Z) : (R.seen i Z).Finite := by
  let := QuotientGroup.discreteTopology (A.plaque i).openK
  choose C hc mem using h
  let t (x : A.trial i) : Set (Station A i) := QuotientGroup.mk '' C x
  have fin (x) : (t x).Finite :=
    ((hc x).image QuotientGroup.continuous_mk).finite_of_discrete
  apply (finite_iUnion fin).subset
  rintro s ⟨x,m⟩
  exact mem_iUnion.mpr ⟨x,_,mem x _ m,R.ok i s⟩

omit [SMul J X] in
lemma meets (i a) : (A.plaque i).Meets a (range (R.rep i)) := by
  intro g _
  exact ⟨_, QuotientGroup.eq.mp (R.ok i (QuotientGroup.mk g)).symm,
    _,(mul_inv_cancel_left g _).symm⟩

end Assign

namespace WallTest.Works

variable {A : Patrol P X} {T : WallTest P X} {ξ ε c d j : ℝ}
  (w : T.Works ξ ε c d j A) (R : Assign A)
include w

lemma tally_bound {vol : Subgroup J → ℝ}
    (hw : ∀ r, T.wt r = P.μ r.S / vol r.K)
    (s : ∀ i, Station A i) :
    j ^ T.dim * (∑ i, R.tally i (s i) / vol (A.plaque i).K) ≤ (1 + ε)*T.I := by
  refine le_trans (le_of_eq (congrArg (j ^ T.dim * ·) ?_)) w.count
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Assign.tally,Assign.event,P.invariant (A.plaque i).large,hw,mul_div_assoc]

lemma offers_safe (a : D) :
    ∀ x ∈ R.offers a, T.safe (P.diagram a) x c := by
  rintro _ ⟨i,s,m,x,rfl⟩
  exact w.safety _ i x x.property _ (((A.plaque i).mem_occ_diagram _ _).mpr m)

lemma offers_tested {ι : Type} (a : ι → D) (b : EReal) (u : ι → X → EReal) (F : ℝ)
    (adm : ∀ i, T.admissible (P.diagram (a i)) b (u i))
    (hF : min b (⨅ i, ⨅ x, u i x) = F)
    (room : ↑(F + ξ : ℝ) < b) :
    ∃ i, ∃ x ∈ R.offers (a i),
      Tested c d j (F+ξ) (fun s => sInf (u i '' T.ball x s)) := by
  obtain ⟨k,hit⟩ := w.success (P.diagram ∘ a) b u F adm hF room
  obtain ⟨i,_,⟨s,rfl⟩,occ,x,m,t⟩ := hit _ fun i => R.meets i _
  exact ⟨k,_,⟨i,s,((A.plaque i).mem_occ_diagram _ _).mp occ,⟨x,m⟩,rfl⟩,t⟩

end WallTest.Works
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
