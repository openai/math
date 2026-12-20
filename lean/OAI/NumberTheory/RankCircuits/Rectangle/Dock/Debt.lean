/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Wind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {z} {K L M N : z.soil p}

lemma Link.refl (K : z.soil p) : z.Link K K := by
  standardize; intro; exact Linked.refl _

lemma Link.symm (h : z.Link K L) : z.Link L K := by
  standardize with h; exact fun c => (h c).symm

lemma Link.trans (h : z.Link K L) (k : z.Link L M) : z.Link K M := by
  standardize with h k; exact fun c => (h c).trans (k c)

variable (z)

/-- Signed volume. -/
@[internal] def debt (K L : z.soil p) := z.vol K L - z.vol L K
@[internal] def delta (K L : z.soil p) (c) := z.density K L c - z.density L K c

lemma debt_eval (K L : z.soil p) : z.debt K L = heval (z.cloud p) (z.delta K L) :=
  (eval_subNative _ (f := z.density K L) (g := z.density L K) (by standardize; exact ⟨_,fun _ => rfl⟩) (by standardize; exact ⟨_,fun _ => rfl⟩)).symm

lemma debt_eq (h : K ≤ L) : z.debt K L = z.vol K L := by rw [debt,z.vol_zero h,sub_zero]

lemma debt_nonneg (h : K ≤ L) : 0 ≤ z.debt K L := by rw [z.debt_eq h]; exact z.vol_nonneg ..

lemma debt_neg (K L : z.soil p) : -z.debt K L = z.debt L K := neg_sub ..

lemma debt_self (K : z.soil p) : z.debt K K = 0 := sub_self _

lemma delta_eq (h : K ≤ L) (c) : z.delta K L c = z.density K L c := by
  standardize with h; rw [Atlas.len,Atlas.len,c.P.len_zero (h c),zero_div,zero_div,sub_zero]


lemma debt_add (h : z.Link K L) (k : z.Link L M) :
    z.debt K L + z.debt L M = z.debt K M := by
  rw [debt_eval,debt_eval,debt_eval,←eval_addNative _ (f := z.delta K L) (g := z.delta L M)
    (by standardize; exact ⟨_,fun _ => rfl⟩) (by standardize; exact ⟨_,fun _ => rfl⟩)]
  congr 1; funext c
  unfold delta density
  simp only [←sub_div,←add_div]
  congr 2
  standardize with h k
  exact c.P.gap_add (h c) (k c)

lemma debt_wind (u : z.Wind p) (K L) : z.debt (u ◃ K) (u ◃ L) = z.debt K L := by
  rw [debt, u.vol,u.vol]; rfl

end Params
end OAI.NumberTheory.RankCircuits.Square
