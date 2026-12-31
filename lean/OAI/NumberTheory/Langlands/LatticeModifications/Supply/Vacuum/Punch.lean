module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Factory.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Grip
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Factory.SingleTest

/-!
# Factory results
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {N : Ac.{0}} [Tensor N] {T : Tray} {F : Face}
  {r : RateCard} {w : Weave N Badge} {c : Cost N} {j : Job}
variable {A X B Y C : Tokens} {m n : Marker}

lemma Factory.checks [RotorKit.{0,0}] (h : Factory T F r w c j)
    (g : Grip T F r (5*j.e)) {v : (Col → ℝ) → ℝ}
    (k : ∀ x, 0 ≤ x → F.supports x →
      ∏ s ∈ F.slots, h.σ s (restrict x s) = v x) :
    Checks T.kit F r.scale (T.weaveBook w) c v j.R (5*j.e) j.d j.η j.count := by
  apply Reprint.checks
  exact {
    hw := h.hw
    valid := h.sonde.studio.valid
    rank {A m} a := by
      have d : h.toRoom.volume A = v A.widthR :=
        k _ a.toBox.widthR_nonneg (fun x n => by simp [Tokens.widthR,a.supp x n])
      rw [←d]
      exact (h.rank a).trans h.small
    push a u k p := h.push a u k (.inl p)
    plain := h.single_plain
    trim_plain := h.trim_plain
    print_plain f := h.print_plain f
    ratio a b f := g _ _ a.valid a.slots a.marked.subset b f
  }

lemma checks_mono {K : Kit} {s : Scale} {b : Book N Token} {v} {R R' e d η : ℝ} {q : ℕ}
    (l : R ≤ R') (h : Checks K F s b c v R' e d η q) :
    Checks K F s b c v R e d η q where
  rank a := h.rank (a.mono l)
  insert a b := h.insert (a.mono l) (b.mono l)
  trim a b := h.trim (a.mono l) (b.mono l)

  bank a b := h.bank (a.mono l) (b.mono l)
  ratio a := h.ratio (a.mono l)

lemma slim_mono {s : Scale} {R R' M e u : ℝ} (l : R ≤ R') (g : e ≤ u)
    (h : Slim T F s c w R' M e) : Slim T F s c w R M u := by
  intro _ _ a _ d
  obtain ⟨x,y⟩ := h _ _ (a.mono l) _ d
  exact ⟨x,y.trans (mul_le_mul_of_nonneg_right g (s.pos _).le)⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
