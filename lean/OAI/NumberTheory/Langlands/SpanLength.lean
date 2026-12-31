module

public import OAI.NumberTheory.Langlands.PP.Track.Spanned.Span
public import OAI.NumberTheory.Langlands.SubLength

/-!
# Lengths through a span
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u
variable {C D : Ac.{u}} [Abel D] {F H G : AF C D} {V : Type} [AddCommGroup V]
variable {L : D → V} (hL : H.SubAdd L)

include hL

theorem AF.SubAdd.push_monic {X : C} {Y : D} {f : Mor (H X) Y}
    (hf : f.Monic) (S : Sb (H X)) :
    L (f.push S).obj = L S.obj := by
  have h := hL S (f.shortRestrict S)
  have h0 : L (⊥ : Sb (H X)).obj = 0 := (H.subLength L hL).bot (X := X)
  rw [hf.ker, inf_bot_eq, h0, zero_add] at h
  exact h.symm

theorem AF.SubAdd.pull_epic {X : C} {Y : D} {f : Mor (H X) Y}
    (hf : f.Epic) (S : Sb Y) :
    L (f.pull S).obj = L f.ker.obj + L S.obj := by
  have h := hL _ (f.shortRestrict (f.pull S))
  rw [hf.push_pull, inf_eq_right.mpr (f.ker_le_pull _)] at h
  exact h

namespace PP.Track.Spanned

variable {t : F.pp.Track} {i : AT H F} {p : AT H G}
variable (h : t.Spanned i p)

theorem len_chart {X : C} (x : Sb (G X)) :
    L (Sb.obj (h.chart X x).val) = L (Sb.obj (t.lo X)) + L x.obj := by
  rw [h.chart_val, ← h.kernel, hL.push_monic (h.monic X), hL.push_monic (h.monic X)]
  exact hL.pull_epic (h.epic X) x

end PP.Track.Spanned
end OAI.NumberTheory.Langlands
