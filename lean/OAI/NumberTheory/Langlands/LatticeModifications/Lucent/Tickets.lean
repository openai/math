module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Annual.Files
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Costs
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.LocalPay

/-!
Joint billing on two finite stencils.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal
variable {ι F τ : Type}

structure Ticket (ι F τ : Type) where
  s : τ → F
  y : τ → ι → ℝ
  b : τ → ℝ
  pos : Finset τ
  neg : Finset τ

namespace Ticket

variable (T : Ticket ι F τ)

def In (K : Set (ι → ℝ)) := ∀ i, T.y i ∈ K

def less (c : (ι → ℝ) → ℝ) : Ticket ι F τ := { T with b := fun i => T.b i - c (T.y i) }

variable {α : Type*} [Lattice α] [Ranked α] [OrderBot α]

def atSet (D : Chart ι F α) (t : Finset τ) := t.sup (fun i => D (T.s i) (T.y i) (T.b i))

def cost (D : Chart ι F α) := gap (T.atSet D T.pos) (T.atSet D T.neg)

variable [Fintype τ]
  {β : Type*} [Lattice β] [Ranked β] [OrderBot β]
  {D : Chart ι F α} {E : Chart ι F β} {K : Set (ι → ℝ)}

lemma cut (h : T.In K) {c} (p : LocalPay K D E c) : (T.less c).cost D ≤ T.cost E :=
  p T.s T.y h T.b T.pos T.neg

lemma le (h : T.In K) (p : LocalPay K D E 0) : T.cost D ≤ T.cost E := by
  have e : T.less 0 = T := by simp [less]
  simpa only [e] using T.cut h p

lemma covers (h : T.In K) (p : LocalPay K D E 0) (a : Addr ι F) (hy : a.point ∈ K)
    (t : Finset τ) :
    gap (a.bill D) (T.atSet D t) ≤ gap (a.bill E) (T.atSet E t) := by
  let f : Option τ → Addr ι F := Option.elim' a (fun i => ⟨T.s i, T.y i, T.b i⟩)
  let g : τ ↪ Option τ := ⟨some, Option.some_injective τ⟩
  have hf (i) : (f i).point ∈ K := by
    cases i with
    | none => exact hy
    | some i => exact h i
  have u := p (fun i => (f i).score) (fun i => (f i).point) hf (fun i => (f i).fee)
    {none} (t.map g)
  simp only [Pi.zero_apply, sub_zero, Finset.sup_singleton, Finset.sup_map] at u
  exact u

lemma total (h : T.In K) (p : LocalPay K D E 0) (t : Finset τ) :
    gap (T.atSet D t) ⊥ ≤ gap (T.atSet E t) ⊥ := by
  simpa only [Pi.zero_apply, sub_zero, Finset.sup_empty] using! p T.s T.y h T.b t ∅

structure Roof [Preorder F] (a : Addr ι F) : Prop where
  score i : a.score ≤ T.s i
  fee i : T.b i ≤ a.fee
  depth i j : T.b i * a.point j ≤ a.fee * T.y i j

lemma roof [Fintype ι] [Zero F] [SemilatticeInf F]
    (k : Region K) (h : T.In K) (z : ι → ℝ) : ∃ a, T.Roof a ∧ a.point = z := by
  have : Nonempty F := ⟨0⟩
  obtain ⟨s, hs⟩ := (finite_range T.s).bddBelow
  have h₁ : ∀ᶠ b in atTop, ∀ i, T.b i ≤ b := eventually_all.mpr fun _ => eventually_ge_atTop _
  have h₂ : ∀ᶠ b in atTop, ∀ i j, T.b i * z j ≤ b * T.y i j := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)
    simpa only [div_le_iff₀ (k.pos (h i) j)] using eventually_ge_atTop (T.b i * z j / T.y i j)
  obtain ⟨b, u, v⟩ := (h₁.and h₂).exists
  exact ⟨⟨s, z, b⟩, ⟨fun i => hs (mem_range_self i), u, v⟩, rfl⟩

variable [Preorder F] [Zero F] [Lowers α] [Lowers β] {δ : F → ℝ}

omit [Fintype τ] in
private lemma breakup [DecidableEq τ] (k : Region K) (h : T.In K)
    (q : Tidy K δ D) {a} (r : T.Roof a) (hy : a.point ∈ K) :
    gap (a.bill D) (T.atSet D (T.pos ∪ T.neg)) + T.cost D + gap (T.atSet D T.neg) ⊥ =
      gap (a.bill D) ⊥ := by
  have le : T.atSet D (T.pos ∪ T.neg) ≤ a.bill D :=
    Finset.sup_le fun i _ =>
      (nested k (q.outline _) (h i) hy (r.fee i) (r.depth i)).trans
        (q.anti hy (r.score i) _)
  rw [gap_subtract le, cost]
  unfold atSet
  rw [Finset.sup_union]
  simp only [gap_eq, sup_bot_eq]
  ring

lemma slack (k : Region K) (h : T.In K) (p : LocalPay K D E 0)
    (q : Tidy K δ D) (q' : Tidy K δ E) {a} (r : T.Roof a) (hy : a.point ∈ K) :
    T.cost E ≤ T.cost D + (gap (a.bill E) ⊥ - gap (a.bill D) ⊥) := by
  classical
  linarith only [T.breakup k h q r hy, T.breakup k h q' r hy, T.total h p T.neg,
    T.covers h p a hy (T.pos ∪ T.neg)]

end Ticket

universe u
namespace Annual
variable {I : Type u} {J : Type} {U : UFrame I} {V : UFrame J}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)]
  [Serre.Available.{u}] {P : Depot J} {A : Annual U V P C}

lemma Binds.cost {D : A.Shelf ι F} {G : Chart ι F A.packed} {K}
    (h : A.Binds K D G) (T : Ticket ι F τ) (t : T.In K) :
    Tendsto (fun j => ∑ r, T.cost (D j r) / A.mix.par j) V.f (𝓝 (T.cost G)) := by
  have reads (p : Finset τ) : A.Files (fun j r => T.atSet (D j r) p) (T.atSet G p) :=
    files_finsetSup p (fun i => h _ (t i) _ _)
  exact (reads _).gap (reads _)

end Annual

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
