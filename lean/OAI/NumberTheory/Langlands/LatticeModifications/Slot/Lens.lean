module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Matin.MatinPull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Sharp probe from stills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands


open scoped Ac
open Cyc ArithmeticShtukas

variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  [TensorMeasured (FG C)]
variable {N : Ac.{0}} [Tensor N] {S : WireSys N} {F : TFun N (FB C)}
variable {X Q Z : N} (s : Still S F)

private theorem placeCyl (x : S.pred X) :
    ((gen C).map (F.mul X Q).hom).pull (s.genCut (S.ten.cyl Q x)) =
      (s.genCut x).tensor (⊤ : Sb (gen C (F Q))) := by
  rw [Sb.tensor_top]
  refine Eq.trans (congrArg _ (s.app_cyl Q x)) ?_
  change ((gen C).map (F.mul X Q).hom).pull
    ((aid _ ≫ₐ (gen C).map (F.mul X Q).hom).push _) = _
  rw [Mor.aid_seq]
  exact ((gen C).iso (F.mul X Q)).hom_monic.pull_push _

theorem sharp_still (x : ℤ → S.pred X) (ε : ℝ) (E : Diary p C)
    (hp : 0 < S.mass Q) (r : Mor (X ⊗ₒ Q) Z)
    (a : S.pred Z) (b : ℤ → S.pred Z)
    (flat : ∀ j, rk (a ⊔ b j) = rk (a ⊔ b 0))
    (fits : ∀ j, dist (S.ten.cyl Q (x j)) (S.pre r (a ⊔ b j)) ≤ ε * S.mass Q)
    (z : K p → Sb (gen C (F Z)))
    (admits : E.admits (F Z) z)
    (sample : ∀ j, z (base p j) = s.genCut (b j))
    (jump : ∀ η > 0, ∃ D > 0, ∀ (j : ℤ) (u), Good u → ∀ t > 0,
      Contact (D * t) u (base p j) →
        dist (genRed t (z u)) (genRed t (z (base p j))) ≤ η * t) :
    ∃ g : Glass E (F X), g.Sharp (fun j => s.genCut (x j)) ε := by
  have mass : len (FG C) (gen C (F Q)) = S.mass Q := by
    rw [← Sb.rk_top]
    exact (s.mass_eq Q).symm
  let g : Glass E (F X) := ⟨F Q, by rwa [mass], F Z, (F.mul X Q).hom ≫ₐ F.map r,
    s.genCut a, z, admits⟩
  have union (j) : g.union (base p j) = s.genCut (a ⊔ b j) := by
    change s.genCut a ⊔ z _ = _
    rw [sample]
    exact (s.app_sup ..).symm
  refine ⟨g, ?_, ?_, jump⟩
  · intro j
    rw [union, union]
    exact (s.rk_app _).trans ((flat j).trans (s.rk_app _).symm)
  intro j
  rw [Glass.screen, union, dist_comm]
  change dist ((s.genCut (x j)).tensor (⊤ : Sb (gen C (F Q))))
    (((gen C).map ((F.mul _ _).hom ≫ₐ F.map r)).pull _) ≤
      ε * len (FG C) (gen C (F Q))
  rw [← placeCyl, AF.map_seq, Mor.seq_pull, mass]
  refine (Mor.dist_pull_le ..).trans ?_
  have eq : ((gen C).map (F.map r)).pull (s.genCut (a ⊔ b j)) =
      s.genCut (S.pre r (a ⊔ b j)) := (s.app_pre ..).symm
  rw [eq]
  exact (s.dist_app _ _).le.trans (fits j)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
