module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-!
# Shears and sibling deck

Paper 4 supplementary d+1 sleeve: alongside a single lane,
add a sibling of the same tempo and shape, with higher name.
The sleeve will both use the new sibling's dust and retain
the old lane and mark.

-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

noncomputable section

open Supply Filter

variable {I : Type} {U : UFrame I}

structure Shears (U : UFrame I) where
  a : Card U
  dim : ℕ
  fan : ℕ → ℕ+

namespace Shears

variable (p : Shears U)

abbrev dims (_ : ℕ) : ℕ := p.dim

def sibling : Card U :=
  { p.a with name := p.a.name + 1 }

open scoped Classical in
def pair : Deck U :=
  {p.a, p.sibling}

def lit (n : ℕ) : Bool := n == p.sibling.name

theorem gt : p.a.name < p.sibling.name := Nat.lt_succ_self _

@[simp] theorem lit_a : p.lit p.a.name = false := by simp [lit, p.gt.ne]
@[simp] theorem lit_sibling : p.lit p.sibling.name = true := by simp [lit]

theorem mem {b : Card U} : b ∈ p.pair ↔ b = p.a ∨ b = p.sibling := by
  classical
  simp [pair]

theorem spine : p.a ∈ p.pair := p.mem.mpr (.inl rfl)
theorem edge : p.sibling ∈ p.pair := p.mem.mpr (.inr rfl)

theorem nonempty : p.pair.Nonempty := ⟨_, p.spine⟩

theorem sub : {p.a} ⊆ p.pair := Finset.singleton_subset_iff.mpr p.spine

theorem tempo (b) (h : b ∈ p.pair) : b.tempo = p.a.tempo := by
  rcases p.mem.mp h with rfl|rfl <;> rfl

theorem shape (b) (h : b ∈ p.pair) : b.shape = p.a.shape := by
  rcases p.mem.mp h with rfl|rfl <;> rfl

theorem covers {F : Face} (h : F ⊆ p.a.shape) : p.pair.Covers F := by
  intro b hb
  rwa [p.shape b hb]

theorem le {b c} (h : b ∈ p.pair) (k : c ∈ p.pair) : b ≤ c :=
  ⟨((p.tempo _ h).trans (p.tempo _ k).symm).le, ((p.shape _ h).trans (p.shape _ k).symm).le⟩

theorem cofinal : ∃ b ∈ ({p.a} : Deck U), ∀ c ∈ p.pair, c.tempo ≤ b.tempo :=
  ⟨_, Finset.mem_singleton_self _, fun _ h => (p.tempo _ h).le⟩

variable (v : p.a.tempo.Valid)
include v

theorem valid : p.pair.Valid where
  names := by
    intro b hb c hc e
    rcases p.mem.mp hb with rfl|rfl <;> rcases p.mem.mp hc with rfl|rfl
    · rfl
    · exact (p.gt.ne e).elim
    · exact (p.gt.ne e.symm).elim
    · rfl
  tempo b h := by rwa [p.tempo _ h]
  chain _ h _ k := .inl (p.le h k)
  sep _ h _ k := by
    rw [p.tempo _ h, p.tempo _ k]
    exact v.separated

theorem epoch : p.pair.epoch = p.a.tempo.regime.lo := by
  rw [Deck.epoch, p.tempo _ ((p.valid v).first_mem p.nonempty)]

theorem last : p.pair.last = p.a := by
  obtain ⟨w, s⟩ := (p.valid v).last_spec p.nonempty
  have t := s p.a ⟨p.spine, fun _ h => p.le h p.spine⟩
  rcases p.mem.mp w.1 with e|e
  · exact e
  rw [e] at t
  exact (p.gt.not_ge t).elim

omit v in
theorem same_mark {m n : Roster I} {F} (h : m.Decks ({p.a} : Deck U) F)
    (k : n.Decks p.pair F) :
    m.mark F =ᶠ[U.f] n.mark F := by
  have e : ({p.a} : Deck U).last = p.a :=
    Finset.mem_singleton.mp (h.valid.last_mem h.nonempty)
  have hl := h.lane
  have kl := k.lane
  rw [e] at hl
  rw [p.last (k.valid.tempo _ p.spine)] at kl
  exact (hl.trans kl.symm).fun_comp (fun l => l.last F)

end Shears
end
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
