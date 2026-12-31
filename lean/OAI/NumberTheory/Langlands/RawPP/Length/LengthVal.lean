module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.RawPP.PPOps
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

open scoped Ac

variable {C : Ac} {S : PP C} {G : Type} [AddCommGroup G] (L : S.Length G)
variable {X Y : C}

theorem map_of_inf_eq_bot (f : Mor X Y) (p : S.pred X) (h : p ⊓ S.pre f ⊥ = ⊥) :
    L (S.map f p) = L p := by
  conv => rhs; rw [L.add f p, h, L.bot, zero_add]

theorem map_of_pre_eq_bot (f : Mor X Y) (p : S.pred X) (h : S.pre f ⊥ = ⊥) :
    L (S.map f p) = L p :=
  L.map_of_inf_eq_bot f p (by rw [h, inf_bot_eq])

@[simp] theorem map_inl (Y) (p : S.pred X) :
    L (S.map (bip.inl : Mor X (bip X Y)) p) = L p :=
  L.map_of_pre_eq_bot _ p (by simp [pp_chase])

@[simp] theorem map_inr (X) (q : S.pred Y) :
    L (S.map (bip.inr : Mor Y (bip X Y)) q) = L q :=
  L.map_of_pre_eq_bot _ q (by simp [pp_chase])

theorem mulVal_add_dom (R : S.pred (bip X Y)) :
    L (S.mulVal R) + L (S.dom R) = L R := by
  have e : R ⊓ S.pre bip.fst ⊥ = S.map bip.inr (S.mulVal R) := by
    simp [pp_chase]; grind
  have a := L.add bip.fst R
  rw [e, L.map_inr] at a
  exact a.symm

theorem ker_add_ran (R : S.pred (bip X Y)) :
    L (S.ker R) + L (S.ran R) = L R := by
  have e : R ⊓ S.pre bip.snd ⊥ = S.map bip.inl (S.ker R) := by
    simp [pp_chase]; grind
  have a := L.add bip.snd R
  rw [e, L.map_inl] at a
  exact a.symm

@[simp] theorem prod (p : S.pred X) (q : S.pred Y) :
    L (S.prod p q) = L p + L q := by
  have hk : S.ker (S.prod p q) = p := by simp [pp_chase]
  have hr : S.ran (S.prod p q) = q := by
    simp [pp_chase]
    exact fun _ _ => ⟨0, S.model.zero_mem p⟩
  rw [← L.ker_add_ran, hk, hr]

theorem sup_add_inf (p q : S.pred X) :
    L (p ⊔ q) + L (p ⊓ q) = L p + L q := by
  let R : S.pred (bip X X) := S.pre bip.fst p ⊓ S.pre (bip.snd - bip.fst) q
  have hd : S.dom R = p := by
    simp [R, pp_chase]
    exact fun x _ => ⟨x, by simp⟩
  have hv : S.mulVal R = q := by simp [R, pp_chase]
  have hk : S.ker R = p ⊓ q := by simp [R, pp_chase]
  have hr : S.ran R = p ⊔ q := by simp [R, pp_chase, ← eq_sub_iff_add_eq']
  rw [add_comm, ← hr, ← hk, L.ker_add_ran, ← L.mulVal_add_dom, hd, hv, add_comm]

end OAI.NumberTheory.Langlands.RawPP.Length
