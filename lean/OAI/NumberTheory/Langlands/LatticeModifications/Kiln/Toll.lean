module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Span

/-!
# Loaded fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y Z : Badges}
variable {L : Face} {c : Cell Badge} {J : Finset Badges} {a g : ℝ}

lemma fee_cost_pos (f : S.Fee s L c a g) : g < a := by
  apply lt_of_le_of_lt _ f.surplus
  have : (1:ℝ) ≤ c.G.card := by exact_mod_cast f.grains.card_pos
  exact le_mul_of_one_le_left f.grain_pos.le this

lemma fee_base_pos (f : S.Fee s L c a g) : 0 < a := f.grain_pos.trans (fee_cost_pos f)

lemma fee_load (f : S.Fee s L c a g) (y : Y ∈ c.G) : Load S c.A (c.A ∪ Y) :=
  .one f.base.sub (f.each Y y).sub (f.lags Y y)

lemma fee_fits (f : S.Fee s L c a g) : c.Fits S.inventory :=
  ⟨f.base.sub,fun _ y => Finset.mem_powerset.mpr (f.each _ y).sub,fun y => f.disj _ y⟩

lemma fee_add (f : S.Fee s L c a g) (y : Y ∈ c.G) :
    width (c.A ∪ Y) = ray L (a+g) := by
  rw [width_union (f.disj _ y),f.width_base,f.width_grains _ y]
  ext; simp only [Pi.add_apply,ray]
  split <;> simp

lemma fee_right (f : S.Fee s L c a g) (j) : Load S c.A (Stove.right c.A c.G j) :=
  fee_load f j.mates.mem

lemma fee_used (f : S.Fee s L c a g) : ∀ Y ∈ c.G, Used S (c.A ∪ Y) :=
  fun _ y => (fee_load f y).used f.base

lemma fee_smaller (f : S.Fee s L c a g) (j : J ⊆ c.G) (ne : J.Nonempty) :
    S.Fee s L ⟨c.A,J⟩ a g :=
  ⟨f.base,f.slots,f.width_base,ne,
    fun _ y => f.each _ (j y),fun _ y => f.width_grains _ (j y),
    fun _ y => f.lags _ (j y),fun _ y => f.disj _ (j y),
    fun _ y _ z => f.pairs (j y) (j z),
    f.grain_pos,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card j) f.grain_pos.le) f.surplus⟩

variable (f : S.Fee s L ⟨X, insert Y J⟩ a g)
include f

lemma fee_step : Load S X (X ∪ Y) := fee_load f (Finset.mem_insert_self ..)

lemma fee_two (Z) (z : Z ∈ J) : Load S X (X ∪ Y ∪ Z) :=
  let h : Z ∈ insert Y J := Finset.mem_insert_of_mem z
  (fee_step f).grow (f.each _ h).sub (f.lags _ h)

lemma fee_apart (y : Y ∉ J) : ∀ Z ∈ J, Disjoint Y Z := by
  intro Z z
  exact f.pairs (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem z) (by rintro rfl; contradiction)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
