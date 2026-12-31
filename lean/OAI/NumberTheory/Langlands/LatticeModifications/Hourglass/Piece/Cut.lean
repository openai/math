module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Piece.Span

/-!
# Top up a fee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

open Finset

namespace Piece
variable {S : Scheme} {d : Draft} {T : Tray} {R : ℝ} {A : Tokens} {z : Cell Badge} {x : Badge}
  (p : Piece S d T R A z x)

/-- Keep the small mandatory payment, reach target charge by topping up. -/
private lemma topUp (S : Scheme) {B : Badges} {v δ : ℚ} (d : 0 < δ)
    (s : S.width B ≤ v)
    {C : Badges} (k : B ⊆ C) (hi : v ≤ S.width C)
    (h : ∀ y ∈ C, y.width S.col ≤ δ) :
    ∃ X, B ⊆ X ∧ X ⊆ C ∧ v ≤ S.width X ∧ S.width X ≤ v + δ := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases f : C ⊆ B
    · exact ⟨C,k,Subset.rfl,hi,by linarith [width_mono S f]⟩
    obtain ⟨y,m,n⟩ := not_subset.mp f
    have e := erase_subset y C
    by_cases w : v ≤ S.width (C.erase y)
    · obtain ⟨X,k,a,r⟩ := ih _ (erase_ssubset m)
        (subset_erase.mpr ⟨k,n⟩) w (fun z j => h z (e j))
      exact ⟨X,k,a.trans e,r⟩
    · have : S.width (C.erase y) + y.width S.col = S.width C := sum_erase_add _ _ m
      exact ⟨C,k,Subset.rfl,hi,by linarith [h y m]⟩

include p

lemma cut (l : S.Legible d T)
    (small : (dials d).wob ≤ mesh d.n)
    (r : T.kit.tokens.card * (dials d).wob ≤ mesh d.n) :
    ∃ X, mandatory S d A z x ⊆ X ∧ X ⊆ z.A.erase x ∧
      mesh d.n ≤ S.width X - S.debit z.G ∧
      S.width X - S.debit z.G ≤ 3 * mesh d.n := by
  have e : S.width (z.A.erase x) + x.width S.col = S.width z.A :=
    sum_erase_add _ _ p.first.mem
  have h := mesh_pos d.n
  obtain ⟨X,a,b,c,k⟩ := topUp S (mul_pos (show (0:ℚ)<2 by decide) h)
    (p.mandatory_bound.trans (le_add_of_nonneg_right h.le)) inter_subset_right
    (by linarith only [p.lower,p.size small p.first.mem,(abs_le.mp (p.near small l r)).1,e,h])
    (fun _ m => p.size small (mem_of_mem_erase m))
  exact ⟨X,a,b,by linarith only [c],by linarith only [k]⟩

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
