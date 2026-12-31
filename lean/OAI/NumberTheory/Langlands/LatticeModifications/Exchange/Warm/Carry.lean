module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Ski
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Sending tightness through a map, and testing on the right
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm

open Pair Party Rink
open scoped Ac

section
variable {S : Ac} [Abel S] [Measured S] {M : Type*} [GeneralizedBooleanAlgebra M]
  {Ω : M}

theorem send_cost {X Y : S} (f : Mor X Y) {K : M → Sb X} {L : M → Sb Y}
    (pull : ∀ ω, f.pull (L ω) = K ω)
    {U V} (cut : f.push U = V) :
    maskCost Ω K U = maskCost Ω L V := by
  subst V
  simp only [maskCost, Mor.gap_gc, pull]

theorem send_funded {X Y : ℕ → S} (f : ∀ k, Mor (X k) (Y k))
    {K : ∀ k, M → Sb (X k)} {L : ∀ k, M → Sb (Y k)}
    {U : ∀ k, Sb (X k)} {V : ∀ k, Sb (Y k)}
    {δ : ∀ k, Mor (X k) (X (k+1))} {e : ∀ k, Mor (Y k) (Y (k+1))}
    (h : Funded Ω K U δ)
    (pull : ∀ k ω, (f k).pull (L k ω) = K k ω)
    (cut : ∀ k, (f k).push (U k) = V k)
    (map : ∀ k, δ k ≫ₐ f (k+1) = f k ≫ₐ e k) :
    Funded Ω L V e := by
  unfold Funded
  refine Eq.mp ?_ h
  refine congrArg₂ Saturates (funext fun k => send_cost _ (pull k) (cut k))
    (funext fun k => send_cost _ (pull (k+1)) ?_)
  rw [← Mor.seq_push, map, Mor.seq_push, cut]

theorem send_tight {I : ℕ → Type*} [∀ k, Finite (I k)]
    {X Y : ∀ k, I k → S} (f : ∀ k i, Mor (X k i) (Y k i))
    {K : ∀ k i, M → Sb (X k i)} {L : ∀ k i, M → Sb (Y k i)}
    {U : ∀ k i, Sb (X k i)} {V : ∀ k i, Sb (Y k i)}
    {δ : ∀ k j i, Mor (X k i) (X (k+1) j)} {e : ∀ k j i, Mor (Y k i) (Y (k+1) j)}
    (h : Tight Ω K U δ)
    (pull : ∀ k i ω, (f k i).pull (L k i ω) = K k i ω)
    (cut : ∀ k i, (f k i).push (U k i) = V k i)
    (map : ∀ k j i, δ k j i ≫ₐ f (k+1) j = f k i ≫ₐ e k j i) :
    Tight Ω L V e := by
  refine send_funded (fun k => bipro.map (f k)) h ?_ ?_ ?_
  · simp only [bipro.pull_prodPi, pull, implies_true]
  · simp only [bipro.push_prodPi, cut, implies_true]
  · exact fun k => matrix_natural _ _ _ _ (map k)

end

theorem send_sends {S : Ac} [Abel S] {A B X Y : S}
    (f : Mor A X) (g : Mor B Y) (hf : f.Epic)
    {U V U' V'} {δ : Mor A B} {e : Mor X Y}
    (h : δ.Sends U V)
    (pull₁ : f.pull U' = U) (pull₂ : g.pull V' = V)
    (map : δ ≫ₐ g = f ≫ₐ e) :
    e.Sends U' V' := by
  rw [Mor.sends_iff_pull, ← hf.push_pull U', Mor.gc, pull₁,
    ← Mor.seq_pull, ← map, Mor.seq_pull, pull₂]
  exact h


variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
  {x : Hall S} {y : Hall S}
variable {τ : Type} {dv : τ → ℕ} {p : Panel dv}
  {m : Mosaic x p} {t : p.Test}
  {d : Deal y x M}

theorem GoodBatch.swap (h : GoodBatch d) : GoodBatch d.swap := by
  obtain ⟨bank, h⟩ := h
  refine ⟨bank, ?_⟩
  rw [← Deal.swap_batch]
  exact h.swap

theorem Ski.sendsR (h : Ski m t) (hd : GoodBatch d)
    (a : y.ix) (ω k j i) :
    (y.wire a ◁ₐ m.printArrow t k j i).Sends
      (d.ker a (m.tile (t.pt i)) ω) (d.ker a (m.tile (t.pt j)) ω) :=
  send_sends _ _ (tBraid _ _).hom_epic (h.sendsL hd.swap a ω k j i)
    rfl rfl (tBraid_nat _ _)

theorem Ski.tightR (h : Ski m t) (hd : GoodBatch d) (Ω : M) (a : y.ix) :
    Tight Ω (fun k (i : t.Layer k) => d.ker a (m.tile (t.pt i)))
      (fun _ _ => ⊤) (fun k j i => y.wire a ◁ₐ m.printArrow t k j i) := by
  refine send_tight (fun _ _ => (tBraid _ _).hom) (h.tightL hd.swap Ω a)
    (fun _ _ _ => rfl) (fun _ _ => ?_) (fun _ _ _ => tBraid_nat _ _)
  rw [Mor.push_top]
  exact Mor.epic_iff_range.mp (tBraid _ _).hom_epic

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm
