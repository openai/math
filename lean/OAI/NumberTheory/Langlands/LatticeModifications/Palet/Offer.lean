module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost.Meter
import OAI.NumberTheory.Langlands.Dominance
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Price for single insertion through a battery cut

`offer E S f B`: optimal price with a rank-one carried multiplier through
parameter `S`. In window gadgets this optimum will be *attained*. At actors it
will suffice to bound it above via a rotor through a trim in the passive category.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac
open Supply

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] (G : Palet N C)
variable {X Y Z X' Y' Z' : N}

abbrev counter : Cost N where
  rank := G.rank
  cost f := G.cost ⊤ f ⊥ / G.W

/-- Hypotheses for passing to actor trim costs. -/
structure Market : Prop where
  meter : G.counter.Meter
  lift {X Y P : N} (f : Mor X Y) (p : Mor P Y) :
    G.map f ⊤ ≤ G.map p ⊤ → ∃ (E : N) (t : Mor (X ⊗ₒ E) (P ⊗ₒ E)),
      G.rank E = 1 ∧ G.counter.Agree (f ▷ₐ E) (t ≫ₐ p ▷ₐ E)

theorem cost_counter (f : Mor X Y) :
    G.counter.cost f = G.cost ⊤ f ⊥ / G.W := rfl

theorem cost_rank' (f : Mor X Y) :
    G.cost ⊤ f ⊥ = (len C).rk (G.ev.map f) := by
  rw [cost, size_bot, sup_bot_eq, sub_zero, size, map, Mor.push_top]
  rfl

theorem comap_seq (f : Mor X Y) (g : Mor Y Z) (C₀ : G.Cut Z) :
    G.comap (f ≫ₐ g) C₀ = G.comap f (G.comap g C₀) := by
  simp [comap, Mor.seq_pull]

theorem cost_seq' (A : G.Cut X) (f : Mor X Y) (g : Mor Y Z) (B : G.Cut Z) :
    G.cost A (f ≫ₐ g) B = G.cost A f (G.comap g B) := by
  rw [cost_comap, cost_comap, comap_seq]

theorem cost_quotient (A : G.Cut X) {f : Mor X Y} {f' : Mor X' Y'}
    {a : Mor X X'} {b : Mor Y Y'} (sq : f ≫ₐ b = a ≫ₐ f') (B' : G.Cut Y') :
    G.cost A f (G.comap b B') = G.cost (G.map a A) f' B' := by
  rw [← cost_seq', sq, cost_seq]

variable (E : N) (S : G.Cut (Y ⊗ₒ E)) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z)

/-- Maximum one-column insertion price (nonnegative by convention). -/
def offer : ℝ :=
  sSup (insert 0 ((fun x => G.fee x ⊤ f B) '' {x | G.Dives E S x}))

private theorem bounded :
    BddAbove (insert 0 ((fun x => G.fee x ⊤ f B) '' {x | G.Dives E S x})) := by
  use G.size (⊤ : G.Cut X)
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact G.size_nonneg _
  · change G.Dives E S x at hx
    exact (G.cost_le ..).trans_eq (by rw [size_wr, hx.rank, mul_one])

theorem offer_nonneg : 0 ≤ G.offer E S f B :=
  le_csSup (bounded ..) (Set.mem_insert ..)

theorem offer_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, G.Dives E S x → G.fee x ⊤ f B ≤ r) :
    G.offer E S f B ≤ r := by
  apply csSup_le ⟨0, Set.mem_insert ..⟩
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact hr
  · exact h x hx

variable {G E S}

theorem Dives.fee_le {x : Spigot Y} (h : G.Dives E S x) :
    G.fee x ⊤ f B ≤ G.offer E S f B :=
  le_csSup (bounded ..) (.inr ⟨x, h, rfl⟩)

theorem Dives.grow {T : G.Cut (Y ⊗ₒ E)} {x : Spigot Y} (h : G.Dives E S x)
    (st : S ≤ T) : G.Dives E T x := by
  obtain ⟨D, hD, e, p⟩ := h.witness
  exact ⟨h.rank, D, hD, e, p.trans (G.wr_mono st)⟩

variable (G)

theorem offer_mono {B B' : G.Cut Z} {T : G.Cut (Y ⊗ₒ E)}
    (st : S ≤ T) (bb : B ≤ B') :
    G.offer E S f B' ≤ G.offer E T f B :=
  G.offer_le _ _ _ _ (G.offer_nonneg ..)
    fun _ h => le_trans (G.cost_mono _ le_rfl (G.wr_mono bb)) ((h.grow st).fee_le f B)

variable (E S)

theorem offer_loss (B' : G.Cut Z) :
    G.offer E S f B ≤ G.offer E S f B' + (G.size (B' ⊔ B) - G.size B) := by
  apply le_trans _ (add_le_add (G.offer_mono _ le_rfl (show B' ≤ B' ⊔ B from le_sup_left)) le_rfl)
  apply G.offer_le _ _ _ _ (add_nonneg (G.offer_nonneg ..)
    (sub_nonneg.mpr (G.size_mono le_sup_right)))
  intro x hx
  apply le_trans _ (add_le_add (hx.fee_le f _) le_rfl)
  unfold fee
  simpa only [sub_self, add_zero, G.size_wr, hx.rank, mul_one] using
    G.cost_loss (plug x.val f) (le_refl (G.wr ⊤ _))
      (G.wr_mono (show B ≤ B' ⊔ B from le_sup_right))

/-- Push a spigot along a wire arrow. -/
def jet (x : Spigot Y) (q : Mor Y Y') : Spigot Y' :=
  ⟨_, x.val ≫ₐ q ▷ₐ _⟩

theorem Dives.jet {G : Palet N C} {E} {S : G.Cut (Y ⊗ₒ E)} {x : Spigot Y} (h : G.Dives E S x)
    (q : Mor Y Y') :
    G.Dives E (G.map (q ▷ₐ E) S) (Palet.jet x q) := by
  obtain ⟨D, hD, e, p⟩ := h.witness
  refine ⟨h.rank, D, hD, e,?_⟩
  change G.map ((x.val ≫ₐ q ▷ₐ _) ≫ₐ Y' ◁ₐ e.hom ≫ₐ _) ⊤ ≤ _
  rw [← map_wr]
  apply le_trans _ (G.map_mono _ p)
  rw [← map_seq]
  apply le_of_eq
  congr 1
  strings

theorem fee_quotient {f' : Mor (X' ⊗ₒ Y') Z'} {a : Mor X X'} {q : Mor Y Y'}
    {b : Mor Z Z'} (sq : f ≫ₐ b = a ⊗ₐ q ≫ₐ f') (x : Spigot Y)
    (A : G.Cut X) (B' : G.Cut Z') :
    G.fee x A f (G.comap b B') = G.fee (jet x q) (G.map a A) f' B' := by
  rw [fee, comap_wr, fee, ← map_wr]
  refine G.cost_quotient _ ?_ _
  rw [plug, plug, Mor.seq_assoc, Mor.seq_assoc, ← wr_seq, sq]
  simp only [jet]
  strings

theorem offer_quotient {f' : Mor (X' ⊗ₒ Y') Z'} {a : Mor X X'} {q : Mor Y Y'}
    {b : Mor Z Z'} (sq : f ≫ₐ b = a ⊗ₐ q ≫ₐ f') (B' : G.Cut Z') :
    G.offer E S f (G.comap b B') ≤ G.offer E (G.map (q ▷ₐ E) S) f' B' := by
  apply G.offer_le _ _ _ _ (G.offer_nonneg ..)
  intro x hx
  rw [G.fee_quotient f sq]
  apply le_trans _ ((hx.jet q).fee_le f' B')
  exact G.cost_mono _ (G.wr_mono le_top) le_rfl

variable {G E} [RotorKit.{0,0}]
open Insert

/-- Through an actor's trim, the rotor price seen in any compatible meter
dominates the one-column price. -/
theorem Market.through_le (m : G.Market) {P : N} (p : Mor P (Y ⊗ₒ E))
    {v : Spigot P} (hv : v.Rotor G.rank) :
    G.offer E (G.map p ⊤) f ⊥ / G.W ≤ G.counter.cost (one f (through p v.val)) := by
  rw [G.cost_counter]
  refine div_le_div_of_nonneg_right ?_ G.pos.le
  apply G.offer_le _ _ _ _ (G.cost_nonneg ..)
  intro x hx
  obtain ⟨D, hD, e, h⟩ := hx.witness
  let u := x.val ≫ₐ Y ◁ₐ e.hom ≫ₐ (tAssoc ..).inv
  rw [← G.map_wr, G.wr_top] at h
  obtain ⟨H, t, hH, a⟩ := m.lift u (p ▷ₐ D) h
  let l := (tAssoc (Y ⊗ₒ E) D H).hom ≫ₐ (tAssoc ..).hom
  have a₀ : (t ≫ₐ (p ▷ₐ D) ▷ₐ H) ≫ₐ l = feed p (t ≫ₐ (tAssoc ..).hom) := by
    unfold feed
    dsimp only [l]
    strings
  have a₁ := a.seq_right m.meter l
  rw [a₀] at a₁
  have h₀ := m.meter.dominates_one hv f p (u ▷ₐ H ≫ₐ l)
    (show G.rank _ = _ by rw [G.isRank.tensor, hx.rank, hH, one_mul])
    (show G.rank _ = _ by rw [G.isRank.tensor, hD, hH, one_mul])
    ⟨_, a₁⟩
  rw [cost_counter, cost_counter, div_le_div_iff_of_pos_right G.pos] at h₀
  apply le_trans _ h₀
  rw [fee, wr_top, wr_bot, ← mul_one (G.cost ..), ← hH, ← cost_wr, G.wr_top, G.wr_bot]
  let v := (tAssoc Z x.carrier H).hom ≫ₐ
    Z ◁ₐ (e.hom ▷ₐ H ≫ₐ (tAssoc ..).hom)
  have mv : G.Moves ⊥ v ⊥ := ⟨(tAssoc ..).hom_isIso.seq
    ((tLeft Z).map_isIso (((tRight H).map_isIso e.hom_isIso).seq (tAssoc ..).hom_isIso)),
    G.map_bot _⟩
  apply le_of_eq
  apply (G.moves_top (tAssoc ..).hom_isIso).cost mv
  simp only [plug, v, one, l, u]
  strings

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
