module

public import OAI.NumberTheory.ShaFiniteness.FS.MaskDef
public import OAI.NumberTheory.ShaFiniteness.FS.Exact
public import OAI.NumberTheory.ShaFiniteness.Fee.Suffix

/-!
# Basic properties of slot masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS

open Stage.Obj

variable {D : Script} [TapeTheory] {S : FS D}
variable {s : S.menu} {X : (S.slot s).obj.Cut}

theorem mask_suffix (S : FS D) (s : S.menu) (t) : S.Mask s (S.suffix s t) := by
  rcases S.suffix_cases s t with e | ⟨v,h,e⟩ <;> rw [e]
  · exact .top
  · exact .ker _ h

namespace Mask

lemma range {T : D.Bop} (h : T.Rat) : S.Mask s ((S.slot s).act T).range :=
  top.map h

lemma branch (h : S.Mask s X) (σ) : S.Mask s ((S.slot s).branch σ X) :=
  h.map (D.rat_proj _)

lemma good (h : S.Mask s X) : (S.slot s).Good X := by
  induction h with
  | bot => exact (S.slot s).good_bot
  | top => exact (S.slot s).good_top
  | view hx => exact hx.good_view _
  | ker t ht =>
    rw [← S.suffix_some s ht]
    exact S.good_suffix _ _
  | inf _ _ h k => exact h.inf k
  | sup _ _ h k => exact h.sup k
  | map _ r h => exact h.map (S.full _) r
  | comap _ r h => exact h.comap (S.full _) r

lemma stable (h : S.Mask s X) : (S.slot s).Stable X := by
  induction h with
  | bot => exact (S.slot s).stable_bot
  | top => exact (S.slot s).stable_top
  | view hx => exact S.tie.stable_view _ hx.good
  | ker t ht =>
    rw [← S.suffix_some s ht]
    exact S.stable_suffix _ _
  | inf _ _ h k => exact h.inf k
  | sup _ _ h k => exact h.sup k
  | map _ r h => exact h.map r
  | comap _ r h => exact h.comap r

lemma split (h : S.Mask s X) : (S.slot s).Split X := by
  induction h with
  | bot => exact (S.slot s).split_bot
  | top => exact (S.slot s).split_top
  | view hx => exact S.tie.split _ hx.good
  | ker t ht =>
    rw [← S.suffix_some s ht]
    exact S.split_suffix _ _
  | inf _ _ h k => exact h.inf k
  | sup _ _ h k => exact h.sup k
  | map _ r h => exact h.map r
  | comap _ r h => exact h.comap r

end Mask
end OAI.NumberTheory.ShaFiniteness.FS
