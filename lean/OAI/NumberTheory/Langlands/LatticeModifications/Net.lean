module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# Finite through-depth nets on anchored strings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt TopologicalSpace Filter

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
  {n : ℕ} {E : Type} [Finite E] {P : Profile n E}
  {D D' : Tags P (WittVector p (unitBall K)) (Frame p K)}
  {d : ℝ} {t : ℕ}


namespace Coset
variable {x y : Coset n E (WittVector p (unitBall K)) (Frame p K)}

lemma Close.anchor_iff (h : Close (Tags.depth p K d) x y) :
    x.Anchored d t ↔ y.Anchored d t :=
  ⟨fun ⟨_,l,c⟩ => ⟨_,l,h.symm.trans c⟩,fun ⟨_,l,c⟩ => ⟨_,l,h.trans c⟩⟩

end Coset

namespace Tags.String

lemma Synch.anchor_iff {x : D.String} {y : D'.String} (h : Synch d x y) :
    x.Anchored d t ↔ y.Anchored d t :=
  and_congr (forall_congr' fun i => (h.lat i).anchor_iff)
    (forall_congr' fun i => (h.aux i).anchor_iff)

lemma often_anchor [SeparableSpace K] (x : D.String) (d : ℝ) :
    ∀ᶠ t in atTop, x.Anchored d t := by
  apply Eventually.and
  · apply eventually_all.mpr
    intro i
    obtain ⟨n,h⟩ := (x.lat i).exists_anchored d
    exact (eventually_ge_atTop n).mono fun _ => h.mono le_rfl
  · apply eventually_all.mpr
    intro i
    obtain ⟨n,h⟩ := (x.aux i).exists_anchored d
    exact (eventually_ge_atTop n).mono fun _ => h.mono le_rfl

variable {α : Type*}


/-- Select finite representatives through depth d in any anchored family. -/
lemma anchor_net (x : α → D.String) (d : ℝ) (t : ℕ) :
    ∃ s : Finset α, (∀ a ∈ s, (x a).Anchored d t) ∧
      ∀ a, (x a).Anchored d t → ∃ b ∈ s, Synch d (x a) (x b) := by
  classical
  let C := (P.Vertex → Fin (t+1)) × (P.Aux → Fin (t+1))
  let fits (a : α) (c : C) :=
    (∀ i, Coset.Close (depth p K d) ((x a).lat i) (Coset.anchor (c.1 i))) ∧
    (∀ i, Coset.Close (depth p K d) ((x a).aux i) (Coset.anchor (c.2 i)))
  let B := {c // ∃ a, fits a c}
  choose rep good using fun c : B => c.property
  refine ⟨(Set.finite_range rep).toFinset, ?_, ?_⟩
  · intro a h
    obtain ⟨c,rfl⟩ := (Set.finite_range rep).mem_toFinset.mp h
    exact ⟨fun i => ⟨_, Nat.lt_succ_iff.mp (c.val.1 i).isLt, (good c).1 i⟩,
      fun i => ⟨_, Nat.lt_succ_iff.mp (c.val.2 i).isLt, (good c).2 i⟩⟩
  · intro a h
    choose v hv gv using h.1
    choose u hu gu using h.2
    let c : B := ⟨⟨fun i => ⟨_, Nat.lt_succ_iff.mpr (hv i)⟩,
      fun i => ⟨_, Nat.lt_succ_iff.mpr (hu i)⟩⟩, a, gv, gu⟩
    refine ⟨rep c, (Set.finite_range rep).mem_toFinset.mpr ⟨_,rfl⟩, ?_⟩
    exact ⟨fun i => (gv i).trans ((good c).1 i).symm,
      fun i => (gu i).trans ((good c).2 i).symm⟩

/-- Transfer anchors through a move on strings respecting synchronized classes. -/
lemma anchor_move [SeparableSpace K] {P' : Profile n E}
    {D'' : Tags P' (WittVector p (unitBall K)) (Frame p K)}
    (x : α → D.String) (y : α → D''.String) {d' : ℝ}
    (h : ∀ a b, Synch d (x a) (x b) → Synch d' (y a) (y b)) (t : ℕ) :
    ∀ᶠ m in atTop, ∀ a, (x a).Anchored d t → (y a).Anchored d' m := by
  obtain ⟨s,_,hs⟩ := anchor_net x d t
  have : ∀ᶠ m in atTop, ∀ b : s, (y b).Anchored d' m :=
    eventually_all.mpr fun _ => often_anchor _ _
  filter_upwards [this] with m hm a ha
  obtain ⟨b,hb,hs⟩ := hs a ha
  exact (h _ _ hs).anchor_iff.mpr (hm ⟨b,hb⟩)

end Tags.String
end OAI.NumberTheory.Langlands.LatticeModifications
