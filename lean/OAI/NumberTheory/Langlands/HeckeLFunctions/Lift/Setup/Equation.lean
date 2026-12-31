module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packets
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Brackets

/-! # Paid brackets -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] {D : Display k} {P : Type}
variable (U : Setup D P)
open Filter
open scoped Topology

/-- After reindexing, principal terms have envelopes. -/
def PaysPrin (X : D.Test) : Prop :=
  ∀ u : ℕ → (U.dec X).Merˣ, ∃ f : X ⟶ X,
    (U.dec X).DOk ((U.family.hom f).dSeq (fun i => Trop.prin k (u i)))

variable [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]

/-- Tropical entry, before the minus sign. -/
def logU (s X) (u : ℕ → (U.ord.O s X)ˣ) : (U.dec X).DSeq :=
  fun i => Trop.map (U.toMer s X).hom (Trop.prin k (u i))

lemma logU_apply (s X u i) :
    U.logU s X u i = Trop.prin k (unitsMap (U.toMer s X) (u i)) := Trop.map_prin ..

/-- Bracket (sequence after a fixed deletion). -/
structure Equation (s X) (p : P) (u : ℕ → (U.ord.O s X)ˣ) : Prop where
  fit : U.ord.Fits s p
  tests : ∃ e : P, 0 ≤ e ∧ U.ord.Fits s e ∧
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, U.ord.Test s X 1 p (ε i • e) (u i)
  ok : (U.dec X).DOk (U.logU s X u)


variable {X Y : D.Test} {p : P} {s : U.ord.S}

lemma pull_logU (f : Y ⟶ X) (u) :
    U.logU s Y (fun i => unitsMap (U.ord.pull s f) (u i)) =
      (U.family.hom f).dSeq (U.logU s X u) := by
  funext i
  rw [Deco.Hom.dSeq_apply]
  unfold logU
  rw [← trop_comp, ← U.pull_toMer, trop_comp]
  exact congrArg _ (Trop.map_prin _ _).symm

variable {U} {u : ℕ → (U.ord.O s X)ˣ}

lemma Equation.packet [Points k] (h : U.Equation s X p u) :
    U.Packet X s p 0 (-U.logU s X u) where
  fit := h.fit
  ok := h.ok.neg
  rows := by
    obtain ⟨_,he,he',_,hε,hε',hh⟩ := h.tests
    refine ⟨_,he,he',_,hε,hε',fun i => row_iff.mpr
      ⟨0,Trop.prin k (u i), .zero, ?_, ?_⟩⟩
    · exact ⟨1,Nat.zero_lt_one,_,by simpa using hh i,one_smul ..⟩
    · rw [map_zero,zero_sub]; rfl

lemma Equation.presented [Points k] [HaveOmega k] (h : U.Equation s X p u) :
    U.ext.Presented 0 p (- (U.dec X).dsym (U.logU s X u)) := by
  have := h.packet.presented
  rwa [tensor_zero, Deco.dsym_neg h.ok] at this

/-- Positive brackets can be chosen ordinary. -/
def Abundant (U : Setup D P) [U.Good] (X : D.Test) : Prop :=
  ∀ p : P, 0 ≤ p → ∃ s u, U.Equation s X p u ∧
    ∀ i, ∃ x, U.ord.inc s X x = (u i : U.ord.O s X)

lemma abundant (hb : U.ord.Brackets) (h : U.PaysPrin X) : U.Abundant X := by
  intro p hp
  obtain ⟨s,e,he,hp,he',hu⟩ := hb p hp
  obtain ⟨ε,-,hε,hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x u hx hu using fun i => hu X (ε i) (hε i)
  obtain ⟨f,hf⟩ := h (fun i => unitsMap (U.toMer s X) (u i))
  refine ⟨s,_,⟨hp,⟨_,he,he',_,hε,hε', fun i => (hu i).pull f⟩, ?_⟩, ?_⟩
  · rw [U.pull_logU, show U.logU s X u = _ from funext (U.logU_apply s X u)]
    exact hf
  intro i
  refine ⟨(baseMap f).unop (x i), ?_⟩
  rw [← ConcreteCategory.comp_apply, ← U.ord.inc_pull, ConcreteCategory.comp_apply,hx]
  rfl

lemma Abundant.presented [Points k] [HaveOmega k] [IsOrderedAddMonoid P]
    (h : U.Abundant X) (p) : ∃ d : VAt U.ds X, U.ext.Presented 0 p d := by
  obtain ⟨_,_,hp,_⟩ := h p⁺ (posPart_nonneg _)
  obtain ⟨_,_,hn,_⟩ := h p⁻ (negPart_nonneg _)
  have := hp.presented.sub hn.presented
  rw [sub_self,posPart_sub_negPart] at this
  exact ⟨_,this⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
