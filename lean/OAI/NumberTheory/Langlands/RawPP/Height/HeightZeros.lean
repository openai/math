module

public import OAI.NumberTheory.Langlands.RawPP.Height
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosed
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Height

variable {C : Ac} {S : PP C} (h : S.Height)

def zeros : S.Closed where
  mem p := h p = 0
  bot := h.bot
  top := h.top
  sup {X p q} a b := by simpa [a,b] using h.sup_le p q
  inf {X p q} a b := by simpa [a,b] using h.inf_le p q
  map {_ _} f {p} a := by simpa [a] using h.map_le f p
  pre {_ _} f {q} b := by simpa [b] using h.pre_le f q

@[simp] theorem zeros_mem {X} (p : S.pred X) : h.zeros.mem p ↔ h p = 0 := .rfl

def fin : S.Closed where
  mem p := h p < ⊤
  bot := by simp
  top := by simp
  sup a b := (h.sup_le _ _).trans_lt (WithTop.add_lt_top.mpr ⟨a,b⟩)
  inf a b := (h.inf_le _ _).trans_lt (WithTop.add_lt_top.mpr ⟨a,b⟩)
  map f _ a := (h.map_le f _).trans_lt a
  pre f _ a := (h.pre_le f _).trans_lt a

@[simp] theorem fin_mem {X} (p : S.pred X) : h.fin.mem p ↔ h p < ⊤ := .rfl

end OAI.NumberTheory.Langlands.RawPP.Height

