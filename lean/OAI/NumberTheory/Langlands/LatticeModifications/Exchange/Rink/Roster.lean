module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.CostLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Positive offer accounting

At a fixed mask, choose any roster of offers. For inputs restricted
to a subobject, the wake is the combined image in the offer, observed
at one atom. Its mass equals the mask cost (charged to the literal
inputs). It behaves naturally under compatible pushforward.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {x : Hall S} {y : Hall S}

structure Roster (d : Deal y x M) (Ω : M) where
  hall : y.Good
  proper : d.Proper
  pick (j : x.ix) : d.OfferAt j
  offers (j) : d.Offered Ω (pick j)

namespace Roster

variable {d : Deal y x M} {Ω : M}

/-- Object in the y category from the offer against j. -/
abbrev tgt (R : Roster d Ω) (j : x.ix) := (R.pick j).tgt
abbrev arrow (R : Roster d Ω) (j : x.ix) := (R.pick j).arrow

abbrev β (R : Roster d Ω) (i : y.ix) (j : x.ix) (a : M) :=
  (y.atom i).output (R.arrow j a)

theorem exists_roster (Ω : M) (hy : y.Good) (hp : d.Proper) (hl : d.Lifts) :
    Nonempty (Roster d Ω) := by
  choose u hu using fun j => hl j Ω
  exact ⟨hy,hp,u,hu⟩

variable (R : Roster d Ω) (i : y.ix) (j : x.ix)

theorem pos (b : Booth y) : b.screen.grid.Pos (R.tgt j) :=
  fun _ => (R.offers j).pos _

theorem asm : Assembly Ω (fun a => y.real.sub (d.ker i j a)) (d.mass i j) (R.β i j) :=
  (R.offers j).assembly i

variable [LengthComplete y.coeff]

theorem ker : (R.β i j Ω).ker = y.real.sub (d.ker i j Ω) := by
  refine (R.asm i j).ker_eq ⟨?_,?_⟩ le_rfl
  · rw [R.proper.bot, AF.sub_top]
  · intro a b
    rw [R.proper.sup, R.hall.scale.exact.sub_inf]

def wake (A : Sb (y.wire i ⊗ₒ x.wire j)) :=
  spread (R.β i j) (y.real.sub A)

theorem mono : Monotone (R.wake i j) :=
  fun _ _ h => mono_spread (y.real.sub_mono h)

theorem wake_top : R.wake i j ⊤ = ⊤ := by
  rw [wake, AF.sub_top, (R.asm i j).spread_top]

theorem wake_sup (A B) : R.wake i j (A ⊔ B) = R.wake i j A ⊔ R.wake i j B := by
  simp only [wake, R.hall.scale.exact.sub_sup, spread_sup]

open Filter Topology

variable (A : Sb (y.wire i ⊗ₒ x.wire j))

theorem tendsto_rk :
    Tendsto (fun p : Finpartition Ω => ∑ a ∈ p.parts, gap A (d.ker i j a)) atBot
      (𝓝 (rk (R.wake i j A))) := by
  have eq a : gap (y.real.sub A) (y.real.sub (d.ker i j a)) = gap A (d.ker i j a) := by
    rw [gap, gap, ← R.hall.scale.exact.sub_inf]
    exact congrArg₂ (· - ·) (R.hall.scale.sb_eq _) (R.hall.scale.sb_eq _)
  simpa only [eq,wake] using (R.asm i j).tendsto_spread (y.real.sub A)

theorem cost : maskCost Ω (d.ker i j) A = rk (R.wake i j A) :=
  (R.tendsto_rk i j A).limUnder_eq

variable {i j}

def Matches {i' : y.ix} {j' : x.ix}
    (f : Mor (y.wire i ⊗ₒ x.wire j) (y.wire i' ⊗ₒ x.wire j'))
    (g : Mor (y.view i (R.tgt j)) (y.view i' (R.tgt j'))) : Prop :=
  ∀ a, R.β i j a ≫ₐ g = y.real.map f ≫ₐ R.β i' j' a

variable {R} {i' : y.ix} {j' : x.ix}
  {f : Mor (y.wire i ⊗ₒ x.wire j) (y.wire i' ⊗ₒ x.wire j')}
  {g : Mor (y.view i (R.tgt j)) (y.view i' (R.tgt j'))}

theorem Matches.push (h : R.Matches f g) :
    g.push (R.wake i j A) = R.wake i' j' (f.push A) := by
  rw [wake, wake, spread_natural h, R.hall.scale.exact.sub_push]

theorem Matches.range (h : R.Matches f g) :
    g.range = R.wake i' j' f.range := by
  simpa only [R.wake_top, Mor.push_top] using h.push ⊤

theorem Matches.monic (h : R.Matches f g)
    (hf : ∀ a, f.pull (d.ker i' j' a) = d.ker i j a) : g.Monic := by
  apply (len_faithful _).monic_of_rk
  change rk g.range = _
  rw [← Sb.rk_top, ← R.wake_top i j, h.range, ← R.cost, ← R.cost, ← Mor.push_top]
  simp only [maskCost, Mor.gap_gc, hf]

end Roster

open Filter Topology

theorem tendsto_cost {d : Deal y x M} {bank : Bank S} (h : d.Good bank)
    (Ω : M) (i : y.ix) (j : x.ix) (A : Sb (y.wire i ⊗ₒ x.wire j)) :
    Tendsto (fun p : Finpartition Ω => ∑ a ∈ p.parts, gap A (d.ker i j a)) atBot
      (𝓝 (maskCost Ω (d.ker i j) A)) := by
  have := h.left_complete
  obtain ⟨R⟩ := Roster.exists_roster Ω h.left h.toProper h.lifts
  rw [R.cost]
  exact R.tendsto_rk i j A

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
