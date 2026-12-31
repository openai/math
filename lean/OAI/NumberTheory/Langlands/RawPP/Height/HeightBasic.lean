module

public import OAI.NumberTheory.Langlands.RawPP.Height
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

/-! Elementary height calculus. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Height

variable {C : Ac} {S : PP C} {X Y : C} (h : S.Height)

theorem sup_le (p q : S.pred X) : h (p ⊔ q) ≤ h p + h q :=
  le_self_add.trans (h.submod p q)

theorem inf_le (p q : S.pred X) : h (p ⊓ q) ≤ h p + h q :=
  le_add_self.trans (h.submod p q)

theorem grade_dom (R : S.pred (bip X Y)) :
    h (S.dom R) + h (S.mulVal R) ≤ h R := by
  have s : R ⊔ S.prod ⊥ ⊤ = S.prod (S.dom R) ⊤ := by
    simp [pp_chase]
    intro x y
    exact exists_congr fun z => ⟨And.left, fun hz => ⟨hz, -z + y, by simp⟩⟩
  have i : R ⊓ S.prod ⊥ ⊤ = S.prod ⊥ (S.mulVal R) := by
    simp [pp_chase]
    intro x y
    by_cases hx : x = 0 <;> simp [hx]
  simpa [s, i] using h.submod R (S.prod ⊥ ⊤)

theorem exchange_image (R : S.pred (bip X Y)) (p : S.pred X) (q : S.pred Y) :
    h (S.image R p ⊔ q) + h (p ⊓ S.image (S.rev R) q) ≤ h R + (h p + h q) := by
  have s : S.mulVal (R ⊔ S.prod p q) = S.image R p ⊔ q := by
    simp [pp_chase]
    intro z
    constructor
    · rintro ⟨x,y,hxy,x',y',⟨hx',hy'⟩,ex,ey⟩
      exact ⟨y, ⟨x, by rw [eq_neg_of_add_eq_zero_left ex]; simpa, hxy⟩, y', hy', ey⟩
    · rintro ⟨y,⟨x,hx,hxy⟩,y',hy',ey⟩
      exact ⟨x, y, hxy, -x, y', ⟨by simpa, hy'⟩, add_neg_cancel x, ey⟩
  have i : S.dom (R ⊓ S.prod p q) = p ⊓ S.image (S.rev R) q := by
    simp [pp_chase]
    intro x
    exact ⟨fun ⟨y,r,a,b⟩ => ⟨a,y,b,r⟩, fun ⟨a,y,b,r⟩ => ⟨y,r,a,b⟩⟩
  rw [← s, ← i, ← h.add p q]
  exact (add_le_add (le_add_self.trans (h.grade_dom _)) (le_self_add.trans (h.grade_dom _))).trans
    (h.submod _ _)


theorem image_le (R : S.pred (bip X Y)) (p : S.pred X) : h (S.image R p) ≤ h R + h p := by
  simpa using le_self_add.trans (h.exchange_image R p ⊥)

theorem exchange (f : Mor X Y) (p : S.pred X) (q : S.pred Y) :
    h (S.map f p ⊔ q) + h (p ⊓ S.pre f q) ≤ h p + h q := by
  have e : S.image (S.graph f) p = S.map f p := by simp [pp_chase]
  have e' : S.image (S.rev (S.graph f)) q = S.pre f q := by simp [pp_chase]
  simpa [e,e'] using h.exchange_image (S.graph f) p q

theorem grade (f : Mor X Y) (p : S.pred X) :
    h (S.map f p) + h (p ⊓ S.pre f ⊥) ≤ h p := by
  simpa using h.exchange f p ⊥

theorem grade' (f : Mor X Y) (q : S.pred Y) :
    h (S.map f ⊤ ⊔ q) + h (S.pre f q) ≤ h q := by
  simpa using h.exchange f ⊤ q

theorem map_le (f : Mor X Y) (p : S.pred X) : h (S.map f p) ≤ h p :=
  le_self_add.trans (h.grade f p)

theorem pre_le (f : Mor X Y) (q : S.pred Y) : h (S.pre f q) ≤ h q :=
  le_add_self.trans (h.grade' f q)

theorem map_eq (f : Mor X Y) (p : S.pred X) (hp : S.pre f ⊥ ≤ p) :
    h (S.map f p) = h p := by
  refine le_antisymm (h.map_le f p) ?_
  simpa [S.pre_map_of_le hp] using h.pre_le f (S.map f p)


theorem pre_eq (f : Mor X Y) (q : S.pred Y) (hq : q ≤ S.map f ⊤) :
    h (S.pre f q) = h q := by
  refine le_antisymm (h.pre_le f q) ?_
  simpa [S.map_pre_of_le hq] using h.map_le f (S.pre f q)

@[simp] theorem map_hom (e : IsoA X Y) (p : S.pred X) : h (S.map e.hom p) = h p :=
  h.map_eq _ _ (by simp)

@[simp] theorem pre_hom (e : IsoA X Y) (q : S.pred Y) : h (S.pre e.hom q) = h q :=
  h.pre_eq _ _ (by simp)

@[simp] theorem map_inv (e : IsoA X Y) (q : S.pred Y) : h (S.map e.inv q) = h q :=
  h.map_hom e.symm q

@[simp] theorem pre_inv (e : IsoA X Y) (p : S.pred X) : h (S.pre e.inv p) = h p :=
  h.pre_hom e.symm p

@[simp] theorem rev (R : S.pred (bip X Y)) : h (S.rev R) = h R := by
  have e : S.rev (S.rev R) = R := by simp [pp_chase]
  have l : h (S.rev (S.rev R)) ≤ h (S.rev R) := h.pre_le _ _
  rw [e] at l
  exact le_antisymm (h.pre_le _ _) l

theorem grade_ran (R : S.pred (bip X Y)) :
    h (S.ran R) + h (S.ker R) ≤ h R := by
  have e : S.dom (S.rev R) = S.ran R := by simp [pp_chase]
  have e' : S.mulVal (S.rev R) = S.ker R := by simp [pp_chase]
  simpa [e,e'] using h.grade_dom (S.rev R)

end OAI.NumberTheory.Langlands.RawPP.Height

