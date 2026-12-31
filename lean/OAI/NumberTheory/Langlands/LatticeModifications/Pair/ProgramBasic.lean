module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Commuting two programs
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac} [Tensor S] [Abel S] [TensorExact S]
variable {X Y Z A B a b : S}

namespace Program

variable (p : Program X)

lemma after_iso (U : Sb (X ⊗ₒ b)) (e : IsoA a b) :
    p.after ((X ◁ₐ e.hom).pull U) = (p.wire ◁ₐ e.hom).pull (p.after U) := by
  have he : (p.wire ◁ₐ e.hom).Epic := ((tLeft _).iso e).hom_epic
  rw [after, left_pull, after, he.pull_sup, iso_pull_spectator,
    ← Mor.seq_pull, ← Mor.seq_pull, assoc_wl]

lemma after_sup_spectator (U : Sb (X ⊗ₒ b)) (V : Sb b) :
    p.after (U ⊔ (tLeft X).sub V) = p.after U ⊔ (tLeft p.wire).sub V := by
  rw [after, (tLeft_exact _).sub_sup, (tAssoc _ _ _).hom_epic.pull_sup,
    assoc_sub_r, sup_right_comm, after]

lemma after_amp (U : Sb (X ⊗ₒ b)) (B : S) :
    p.after (amp B U) = amp B (p.after U) := by
  rw [after, amp_eq, amp_eq, after, (tLeft_exact _).sub_sup,
    (cross _ _ _).hom_epic.pull_sup, cross_sub_l,
    left_pull, left_pull, ← Mor.seq_pull, ← Mor.seq_pull, block_cross,
    Mor.seq_pull, Mor.seq_pull, Mor.seq_pull, cross_sub_r]

lemma after_cross (U : Sb (X ⊗ₒ Y ⊗ₒ b)) :
    (cross Y p.wire b).hom.pull (p.after U) =
      p.second ((cross Y X b).hom.pull U) := by
  rw [after, (cross _ _ _).hom_epic.pull_sup, cross_sub_m,
    second, extendSecond, amp_eq, left_pull,
    ← Mor.seq_pull, cross_block, Mor.seq_pull, Mor.seq_pull]

lemma commute (q : Program Y) (U : Sb (X ⊗ₒ Y ⊗ₒ b)) :
    p.after (q.second U) = q.second (p.after U) := by
  rw [second, second, extendSecond, extendSecond,
    after_sup_spectator, after_iso, after_amp]


lemma second_cross (U : Sb (Y ⊗ₒ X ⊗ₒ b)) :
    (cross p.wire Y b).hom.pull (p.second U) =
      p.after ((cross X Y b).hom.pull U) := by
  apply (cross Y p.wire b).hom_epic.pull_injective
  rw [← Mor.seq_pull, cross_cross, Mor.aid_pull,
    after_cross, ← Mor.seq_pull, cross_cross, Mor.aid_pull]

lemma interchange (q : Program Y) (U : Sb (X ⊗ₒ Y ⊗ₒ b)) :
    (cross q.wire p.wire b).hom.pull (p.after (q.second U)) =
      q.after (p.second ((cross Y X b).hom.pull U)) := by
  rw [after_cross, second_cross, commute]

end Program

variable {R : Type*} [AddCommMonoid R] [PartialOrder R]

lemma Cert.Closed.second {P : Cert X} {s : Scale S R}
    (h : P.Closed s) (q : Program Y) (hb : s.bat q.bat)
    {U : Sb (X ⊗ₒ Y ⊗ₒ b)} (hu : P U) : P (q.second U) := by
  have cyl {a : S} (V : Sb a) : P ((tLeft X).sub V) := by
    obtain ⟨_, f, rfl⟩ := V.exists_range
    rw [left_range, ← Mor.push_top]
    exact h.push _ h.top
  exact h.sup (h.pull _ (h.amplify hb hu)) (cyl _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
