module

public import OAI.NumberTheory.Langlands.RotorRank
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Hall with carrier normalized to rank one
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.SemiAct

open scoped Ac

variable {N C : Ac} [Tensor N] {S : SemiAct C N}
variable {X Z : C} {Y E : N}

private theorem hex (E A Y : N) :
    (tAssoc E A Y).hom ≫ₐ E ◁ₐ (tBraid A Y).hom ≫ₐ (tAssoc ..).inv ≫ₐ
    (tBraid ..).hom ▷ₐ A ≫ₐ (tAssoc ..).hom = (tBraid ..).hom := by
  apply (tBraid Y (E ⊗ₒ A)).hom_isIso.cancel_left.mp
  apply (tAssoc Y E A).hom_isIso.cancel_left.mp
  rw [tSymmetry, raₐ% tHexagon, ← raₐ% wl_seq, tSymmetry, tMap_aid, Mor.aid_seq,
      IsoA.hom_inv_seq, ← raₐ% wr_seq, tSymmetry, tMap_aid, Mor.aid_seq, Mor.seq_aid]

/-- Carrying twice agrees with carrying the tensor. -/
theorem carried_twice (h : S.Coherent) (f : Mor (S X Y) Z) (E A : N) :
    S.carried (S.carried f E) A ≫ₐ (S.assoc ..).hom =
      S.map (S.assoc ..).hom (aid Y) ≫ₐ S.carried f (E ⊗ₒ A) := by
  simp only [carried]
  rw [Mor.seq_assoc, insert_nested _ h, ← raₐ% h.pentagon, ← insert_pre, hex]

variable [Abel C] {r : N → ℝ} {ℓ : Length C ℝ}

theorem Hall.add_carrier (σ : S.RotorSpec r ℓ) {f : Mor (S X Y) Z}
    {U : Sb X} {V : Sb Z} (h : S.Hall f U V) (E : N) :
    S.Hall (S.carried f E) ((S.right E).sub U) ((S.right E).sub V) := by
  rw [Hall, carried, Mor.seq_push, AF.sub.eq_def (S.right E),
      (σ.right_exact Y).sub_range, ← Mor.range_seq]
  change (S.insert _ f).push (S.map (S.map U.incl (aid E)) (aid Y) ≫ₐ _).range ≤ _
  rw [iwr_assoc]
  exact ((Mor.push_mono _ (Mor.range_seq_le ..))).trans (h.insert _)

theorem Hall.combine_carrier (σ : S.RotorSpec r ℓ) {f : Mor (S X Y) Z}
    {U : Sb (S X E)} {V : Sb (S Z E)} (h : S.Hall (S.carried f E) U V) (A : N) :
    S.Hall (S.carried f (E ⊗ₒ A))
      ((S.assoc ..).hom.push ((S.right A).sub U)) ((S.assoc ..).hom.push ((S.right A).sub V)) := by
  rw [Hall, (σ.right_exact Y).sub_push, ← Mor.seq_push]
  change (S.map _ (aid Y) ≫ₐ _).push _ ≤ _
  rw [← carried_twice σ.coherent, Mor.seq_push]
  exact Mor.push_mono _ (h.add_carrier σ A)

/-- Normalize any approximately sharp Hall cut, using the tensor to scale. -/
theorem normalize (σ : S.RotorSpec r ℓ) (hr : ∀ d : ℝ, 0 ≤ d → ∃ X, r X = d)
    (f : Mor (S X Y) Z) {U : Sb (S X E)} {V : Sb (S Z E)} {d : ℝ}
    (he : 0 < r E) (h : S.Hall (S.carried f E) U V)
    (l : ℓ (S X E) - ℓ.sb U + ℓ.sb V ≤ d * r E) :
    ∃ (F : N) (U : Sb (S X F)) (V : Sb (S Z F)), r F = 1 ∧
      S.Hall (S.carried f F) U V ∧ ℓ (S X F) - ℓ.sb U + ℓ.sb V ≤ d := by
  obtain ⟨A, hA⟩ := hr _ (inv_pos.mpr he).le
  refine ⟨_,_,_,?_, h.combine_carrier σ A,?_⟩
  · rw [σ.rank.tensor, hA, mul_inv_cancel₀ he.ne']
  · rw [ℓ.sb_push_monic (S.assoc ..).hom_monic, ℓ.sb_push_monic (S.assoc ..).hom_monic,
        σ.sb_sub, σ.sb_sub, σ.len, σ.rank.tensor, ← mul_assoc, ← σ.len, ← sub_mul, ← add_mul,
        hA, ← div_eq_mul_inv, div_le_iff₀ he]
    exact l

end OAI.NumberTheory.Langlands.SemiAct

namespace OAI.NumberTheory.Langlands.RotorTheorem

open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] {T : ActionA C N} {X Z : C} {Y : N}
variable {r : N → ℝ} {ℓ : Length C ℝ}

/-- Rotor Hall with rank one carrier. -/
theorem hall_unit {v : Spigot Y} (rot : RotorTheorem T r ℓ v)
    (σ : T.RotorSpec r ℓ) (hr : ∀ d : ℝ, 0 ≤ d → ∃ X, r X = d)
    (f : Mor (T X Y) Z) {ε : ℝ} (he : 0 < ε) :
    ∃ (E : N) (U : Sb (T X E)) (V : Sb (T Z E)), r E = 1 ∧
      T.Hall (T.carried f E) U V ∧
      ℓ (T X E) - ℓ.sb U + ℓ.sb V ≤ ℓ.rk (T.insert v.val f) + ε := by
  obtain ⟨_,_,_,hp,h,l⟩ := rot.hall f he
  exact SemiAct.normalize σ.semi hr f hp h l

end OAI.NumberTheory.Langlands.RotorTheorem
