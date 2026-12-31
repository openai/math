module

public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI

@[expose] public section
noncomputable section

/-! # Maps identifying a format as a local box within another -/

namespace OAI.NumberTheory.Langlands.Tensor.Format

variable {X Y α β γ δ : Type}

structure Subbox (A : Format X α) (B : Format X β) (f : α → β) : Prop where
  fmt : ∀ x i j, B.eqAt x (f i) (f j) ↔ A.eqAt x i j
  box : B.IsBox (Set.range f)

namespace Subbox

variable {A : Format X α} {B : Format X β} {f : α → β}

theorem injective (h : Subbox A B f) : Function.Injective f :=
  fun _ _ e => A.sep fun x => (h.fmt x ..).mp (by rw [e])

theorem equiv (e : α ≃ β) (h : ∀ x i j, B.eqAt x (e i) (e j) ↔ A.eqAt x i j) :
    Subbox A B e :=
  ⟨h, fun j _ => e.surjective j⟩

theorem id (A : Format X α) : Subbox A A (fun i => i) :=
  equiv (Equiv.refl _) fun _ _ _ => Iff.rfl

theorem image (h : Subbox A B f) {s} (hs : A.IsBox s) : B.IsBox (f '' s) := by
  intro j hj
  have hx (x) : ∃ i ∈ s, B.eqAt x j (f i) := by
    obtain ⟨_, ⟨i, hi, rfl⟩, e⟩ := hj x
    exact ⟨i, hi, e⟩
  obtain ⟨i, rfl⟩ := h.box j (fun x => by
    obtain ⟨k, _, e⟩ := hx x
    exact ⟨_, ⟨k, rfl⟩, e⟩)
  exact ⟨i, hs i (by simpa only [h.fmt] using hx), rfl⟩

theorem trans (h : Subbox A B f) {C : Format X γ} {g : β → γ}
    (k : Subbox B C g) : Subbox A C (fun i => g (f i)) where
  fmt _ _ _ := (k.fmt ..).trans (h.fmt ..)
  box := Set.range_comp g f ▸ k.image h.box

theorem subtype {s : Set α} (hs : A.IsBox s) :
    Subbox (A.pull (Function.Embedding.subtype (· ∈ s))) A Subtype.val where
  fmt _ _ _ := Iff.rfl
  box := by simpa only [Subtype.range_coe, Set.ofPred_mem_eq]

theorem map (h : Subbox A B f) (φ : X → Y) : Subbox (A.map φ) (B.map φ) f where
  fmt _ _ _ := by simp only [map_eqAt, h.fmt]
  box := h.box.map φ

theorem single (x : X) (hf : Function.Injective f) :
    Subbox (.single x) (.single x) f where
  fmt _ _ _ := by simp only [single_eqAt, hf.eq_iff]
  box j hj := by
    obtain ⟨k, hk, e⟩ := hj x
    exact (single_eqAt .. |>.mp e rfl) ▸ hk

theorem prod (h : Subbox A B f) {C : Format X γ} {D : Format X δ} {g : γ → δ}
    (k : Subbox C D g) :
    Subbox (A.prod C) (B.prod D) (fun i => (f i.1, g i.2)) where
  fmt _ _ _ := and_congr (h.fmt ..) (k.fmt ..)
  box j hj := by
    obtain ⟨a, ea⟩ := h.box j.1 (fun x => by
      obtain ⟨_, ⟨i, rfl⟩, e⟩ := hj x
      exact ⟨_, ⟨_, rfl⟩, e.1⟩)
    obtain ⟨b, eb⟩ := k.box j.2 (fun x => by
      obtain ⟨_, ⟨i, rfl⟩, e⟩ := hj x
      exact ⟨_, ⟨_, rfl⟩, e.2⟩)
    exact ⟨(a, b), Prod.ext ea eb⟩

theorem pi {ι : Type} [Finite ι] {α β : ι → Type}
    {A : ∀ i, Format X (α i)} {B : ∀ i, Format X (β i)}
    {f : ∀ i, α i → β i} (h : ∀ i, Subbox (A i) (B i) (f i)) :
    Subbox (pi A) (pi B) (fun k i => f i (k i)) where
  fmt _ _ _ := forall_congr' fun i => (h i).fmt ..
  box j hj := by
    have hj' (i) : ∃ a, f i a = j i := by
      refine (h i).box _ fun x => ?_
      obtain ⟨_, ⟨k, rfl⟩, e⟩ := hj x
      exact ⟨_, ⟨_, rfl⟩, e i⟩
    obtain ⟨a, ha⟩ := Classical.axiom_of_choice hj'
    exact ⟨a, funext ha⟩

end Subbox
end OAI.NumberTheory.Langlands.Tensor.Format

/-! ## Price monotonicity for local boxes -/

namespace OAI.NumberTheory.Langlands.Tensor

theorem Price.ScoreLaw.subbox_le {X K α β} [Field K] {p : Price X K} {τ}
    (hp : p.ScoreLaw τ)
    [Finite α] [Finite β]
    {A : Format X α} {B : Format X β} {f} (h : A.Subbox B f)
    {t : α → K} {u : β → K} (he : ∀ i, u (f i) = t i)
    {σ ψ} (hψ : B.LocalSum ψ) (hs : ∀ i, σ i = ψ (f i)) :
    p.score A t σ ≤ p.score B u ψ := by
  refine (hp.pad f ?_ ?_ hψ (fun i _ => hs i)).le.trans (hp.mask_le h.box u ψ)
  · refine ⟨h.fmt, fun i => ?_, fun _ h => Set.indicator_of_notMem h _⟩
    rw [Set.indicator_of_mem (Set.mem_range_self i), he]
  · rw [funext hs]
    exact hψ.comp f (fun x => ⟨x, fun i j hij => (h.fmt x i j).mpr hij⟩)

end OAI.NumberTheory.Langlands.Tensor
