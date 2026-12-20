module

public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Moves

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

/-- Every symbol gets an infinite cabin of labels. -/
structure Cabins (Ω α : Type) where
  seat : (α × ℕ) ↪ Ω

namespace Cabins

variable {Ω α β γ : Type}

def room (r : Cabins Ω α) (a : α) : Set Ω :=
  Set.range (fun n => r.seat (a,n))

/-- Room refinement along `f`. -/
def Restrict (r : Cabins Ω α) (s : Cabins Ω β) (f : β → α) :=
  ∀ b, s.room b ⊆ r.room (f b)

lemma refl (r : Cabins Ω α) : r.Restrict r id :=
  fun _ => Set.Subset.rfl

lemma Restrict.trans {r : Cabins Ω α} {s : Cabins Ω β} {t : Cabins Ω γ}
    {f : β → α} {g : γ → β}
    (h : r.Restrict s f) (k : s.Restrict t g) :
    r.Restrict t (f ∘ g) :=
  fun c => (k c).trans (h _)

variable (r : Cabins Ω α)

lemma extend [Nonempty β] (f : α → β) :
    ∃ g : Ω → β, ∀ a i, i ∈ r.room a → g i = f a := by
  refine ⟨Function.extend r.seat (f ∘ Prod.fst) (fun _ => Classical.ofNonempty),?_⟩
  rintro a _ ⟨n,rfl⟩
  exact r.seat.injective.extend_apply ..

lemma thin [Finite β] (g : Ω → β) :
    ∃ s, r.Restrict s id ∧ ∃ f : α → β, ∀ a i, i ∈ s.room a → g i = f a := by
  have sub (a : α) : ∃ b, ∃ e : ℕ ↪ ℕ, ∀ n, g (r.seat (a,e n)) = b := by
    let p n := g (r.seat (a,n))
    obtain ⟨b,h⟩ := Finite.exists_infinite_fiber p
    let e := Infinite.natEmbedding (p ⁻¹' {b})
    exact ⟨b,e.trans (Function.Embedding.subtype _),fun n => (e n).property⟩
  choose f e he using sub
  let k : (α × ℕ) ↪ (α × ℕ) := ⟨fun i => (i.1,e i.1 i.2), by
    rintro ⟨a,n⟩ ⟨b,m⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((e a).injective h)⟩
  refine ⟨⟨k.trans r.seat⟩, ?_,f,?_⟩
  · rintro a _ ⟨n,rfl⟩; exact ⟨e a n,rfl⟩
  · rintro a _ ⟨n,rfl⟩; exact he a n

lemma divide (β : Type) [Finite β] :
    ∃ s : Cabins Ω (β × α), r.Restrict s Prod.snd := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (β × ℕ)
  let k : ((β × α) × ℕ) ↪ (α × ℕ) := ⟨fun i => (i.1.2,f (i.1.1,i.2)), by
    intro i j h
    obtain ⟨e,h⟩ := Prod.mk.inj h
    obtain ⟨d,c⟩ := Prod.mk.inj (hf h)
    exact Prod.ext (Prod.ext d e) c⟩
  refine ⟨⟨k.trans r.seat⟩,?_⟩
  rintro x _ ⟨n,rfl⟩; exact ⟨f (x.1,n),rfl⟩

end Cabins

end OAI.NumberTheory.RankCircuits.Sharp
