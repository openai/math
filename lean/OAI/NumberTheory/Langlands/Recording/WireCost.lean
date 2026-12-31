module

public import OAI.NumberTheory.Langlands.Recording.Wire
import OAI.NumberTheory.Langlands.Recording.WireTile
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Basic properties of wire displacement
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {S : Type*} [Finite S] {X : S → C} (F : Score (Sb (bipro X)))
  {I J K : Type*} [Finite I] [Finite J] [Finite K]

theorem wireCost_nonneg (g : S → Perm I) : 0 ≤ wireCost F g := Score.nd2_nonneg ..

@[simp] theorem wireCost_const (π : Perm I) : wireCost F (fun _ => π) = 0 := by
  rw [wireCost, wire_const_diag, Score.nd2_self]

theorem wireCost_mul (hf : F.L2) (g h : S → Perm I) :
    wireCost F (fun s => g s * h s) ≤ wireCost F g + wireCost F h := by
  unfold wireCost
  rw [wire_mul, IsoA.trans_score]
  have a : (F.diag I).L2 := hf.mapScore _
  calc
    _ ≤ _ := Score.nd2_triangle a
      (show ((wire X g).score (F.diag I)).L2 from by simpa using a) (by simpa using a)
    _ = _ := by rw [IsoA.nd2_score]

theorem wireCost_inv (g : S → Perm I) :
    wireCost F (fun s => (g s)⁻¹) = wireCost F g := by
  unfold wireCost
  rw [wire_inv, ← (wire X g).nd2_score, IsoA.score_symm_score, Score.nd2_comm]

theorem wireCost_tile [Nonempty K] (g : S → Perm I) (g' : S → Perm J) (e : J ≃ K × I)
    (he : ∀ s k i, g' s (e.symm (k,i)) = e.symm (k, g s i)) :
    wireCost F g' = wireCost F g := by
  rw [wireCost, diag_tile F e, ← tile_wire _ g g' e he]
  refine (Sb.tileHom (bipro X) e).nd2_mapScore ?_ _ _
  rw [Sb.scale_tileHom]
  exact_mod_cast Nat.card_pos (α := K)

@[simp] theorem bitCost_const (π : Perm I) : bitCost F (fun _ => π) = 0 :=
  wireCost_const ..

theorem bitCost_mul (hf : F.L2) (p q : S → Perm I) :
    bitCost F (fun s => p s * q s) ≤ bitCost F p + bitCost F q := by
  simp only [bitCost, bit_mul]
  exact wireCost_mul F hf _ _

theorem bitCost_inv (p : S → Perm I) :
    bitCost F (fun s => (p s)⁻¹) = bitCost F p := by
  simp only [bitCost, bit_inv]
  exact wireCost_inv ..

theorem bitCost_sub (p : S → Perm I) (p' : S → Perm J) (e : J ≃ K ⊕ I)
    (he : ∀ s j, e (p' s j) = (Equiv.sumCongr (Equiv.refl _) (p s)) (e j)) :
    bitCost F p' = bitCost F p := by
  refine wireCost_tile F _ _ ((Equiv.arrowCongr e (Equiv.refl Bool)).trans
    (sumArrowEquivProdArrow K I Bool)) ?_
  intro s a b
  funext k
  have ha : ∀ j, (Sum.elim a b) (e ((p' s).symm j)) =
      Sum.elim a (bit (p s) b) (e j) := by
    intro j
    obtain ⟨l,rfl⟩ := (p' s).surjective j
    rw [symm_apply_apply, he]
    cases e l <;> simp
  exact ha k

end OAI.NumberTheory.Langlands.Recording
