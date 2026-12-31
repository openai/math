module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Spread


/-!
# Support arrangement through rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {α β ι ν : Type}
variable [Fintype α] [Fintype β] [Fintype ι]
variable {I : Type} {d : I → Deck t}

/-- Group wires via labels. -/
def Wiring.group {L σ τ : Type*} [Lattice L] [BoundedOrder L] (w : Wiring L σ) (f : σ → τ) :
    Wiring L τ where
  on_ A := w.on_ (f ⁻¹' A)
  mono h k := w.mono h (Set.preimage_mono k)
  inf := w.inf
  sup := w.sup
  bot := w.bot
  top := w.top
  sep := w.sep

variable {D : Deck t} {s : ι → Slat D x} {a : ι → Layout}

abbrev Fits.wire (h : Fits s a) := h.separate.wire.group Sigma.fst

namespace Rule

/-- A rule acts only on the indicated rows (on fitting arrangements). -/
def On (r : Rule d ι) (A : Set ι) : Prop :=
  ∀ (i : I) {x : Ctx R.Bundle} {s : ι → Slat (d i) x} {a : ι → Layout}
    (h : Fits s a), h.wire.on_ A (r.run i s)

namespace On
variable {r u : Rule d ι} {A B : Set ι}

lemma mono (h : r.On A) (l : A ⊆ B) : r.On B :=
  fun _ _ _ _ f ↦ f.wire.mono (h _ f) l

lemma top : (⊤ : Rule d ι).On A :=
  fun _ _ _ _ f ↦ f.wire.top

lemma inf (h : r.On A) (g : u.On A) : (r ⊓ u).On A :=
  fun _ _ _ _ f ↦ f.wire.inf (h _ f) (g _ f)

lemma infs {s : Finset ν} {p : ν → Rule d ι}
    (h : ∀ j ∈ s, (p j).On A) : (s.inf p).On A := by
  intro i _ _ _ f
  rw [run_infs]
  exact f.wire.infs fun j hj ↦ h j hj i f

lemma cable {j k : ι} (hj : j ∈ A) (hk : k ∈ A) (p : I → LProfile G) :
    (cable (d := d) j k p).On A := by
  intro i _ _ a f
  dsimp only [Rule.cable]
  apply f.wire.infs
  intro x hx
  apply f.wire.infs
  intro y hy
  rw [Finset.mem_range, f.count] at hx hy
  exact f.separate.on_edge (i := ⟨j,x,hx⟩) (j := ⟨k,y,hy⟩) hj hk _

end On
end Rule

def zone {α β : Type} (A : Set α) (B : Set β) : Set (α ⊕ β) :=
  Sum.elim A B

open Rule Finset

variable (p : β → α → I → LProfile G)

open Classical in
/-- Anchor-to-pin constraints (stay cables), for selected pins. -/
def fence (S : Set β) : Rule d (α ⊕ β) :=
  ({j | j ∈ S} : Finset β).inf fun j ↦ univ.inf fun k ↦ cable (.inr j) (.inl k) (p j k)

lemma fence_iff (S : Set β) (r : Rule d (α ⊕ β)) :
    r ≤ fence p S ↔ ∀ j ∈ S, ∀ k, r ≤ cable (.inr j) (.inl k) (p j k) := by
  classical
  simp [fence, Finset.le_inf_iff]

lemma fence_run (S : Set β) (i : I) (s : α ⊕ β → Slat (d i) x) (X : x.space.Cut) :
    X ≤ (fence p S).run i s ↔
    ∀ j ∈ S, ∀ k, X ≤ (cable (.inr j) (.inl k) (p j k)).run i s := by
  classical
  simp [fence, Finset.le_inf_iff]

lemma fence_subset {S T : Set β} (l : S ⊆ T) :
    (fence p T : Rule d _) ≤ fence p S :=
  (fence_iff ..).mpr fun _ hj ↦ (fence_iff ..).mp le_rfl _ (l hj)

lemma fence_on {S : Set β} {F : Set (α ⊕ β)}
    (h : ∀ j ∈ S, ∀ k, p j k ≠ (fun _ ↦ 0) → Sum.inr j ∈ F ∧ Sum.inl k ∈ F) :
    (fence (d := d) p S).On F := by
  classical
  unfold fence
  refine On.infs fun j hj ↦ On.infs fun k _ ↦ ?_
  by_cases e : p j k = fun _ ↦ 0
  · rw [e, cable_zero]
    exact On.top
  · obtain ⟨a,b⟩ := h j (mem_filter.mp hj).2 k e
    exact On.cable a b _

lemma fence_zone {S : Set β} {A : Set α}
    (h : ∀ j ∈ S, ∀ k, p j k ≠ (fun _ ↦ 0) → k ∈ A) :
    (fence (d := d) p S).On (zone A S) :=
  fence_on p (fun j hj k e ↦ ⟨hj,h j hj k e⟩)

/-- Full stay constraint. -/
abbrev wall : Rule d (α ⊕ β) := fence p Set.univ

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
