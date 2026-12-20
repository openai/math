/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Rate
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.RankCircuits.WFlags.Cap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096

namespace SQ.Fixture

variable {z : Station} (k : Fixture z)
variable {s : Slot}

/-- Our default raw bundle, width zero. -/
abbrev bank (s : Slot) := z.slot s 0 k.base

lemma d_upper (hs : s.Mod z.u) (U) :
    (k.bank s).d U ≤ₐ[z.u.v] k.tax s := by
  simpa using k.base_upper hs (x := 0) (by trop) U

lemma vol_upper (hs : s.Mod z.u) : (k.bank s).vol ≤ₐ[z.u.v] k.tax s := by
  simpa using k.d_upper hs ⊤

lemma bank_covers (s : Slot) : z.tax s ≤ k.tax s := by
  rw [k.tax_add]
  trop

lemma vol_lower (hs : s.Mod z.u) : -k.tax s ≤ₐ[z.u.v] (k.bank s).vol := by
  have l := k.base_vol_lower (s := s) (x := 0) (by trop) (by trop)
  rtrop only [l, z.tax_covers s, k.bank_covers s]

lemma bank_window (hs : s.Mod z.u) {F : (z.X s).Flag} (hf : F.box 1)
    (lower : ∀ x, -(3*k.tax s) ≤ₐ[z.u.v] (k.bank s).d (F.cut x)) :
    -(7*k.tax s) ≤ₐ[z.u.v] (k.bank s).dg F := by
  have u := (k.bank s).dg_window_lower (g := z.u) (by trop) (by trop) (by trop) hf
    (by norm_num)
    (k := z.roof.fast) (c := z.G.res (-(3*k.tax s))) (by
      intro x _ _
      rtrop only [hs, lower x])
  xrtrop only [hs, u, k.vol_upper hs]

lemma bank_upper (hs : s.Mod z.u) {F : (z.X s).Flag} (hf : F.box 2) :
    (k.bank s).dg F ≤ₐ[z.u.v] 6*k.tax s := by
  have u := (k.bank s).dg_window_upper (g := z.u) (by trop) (by trop) (by trop) hf
    (by norm_num)
    (k := z.roof.fast) (c := z.G.res (k.tax s)) (by
      intro x _ _
      rtrop only [hs, k.d_upper hs (F.cut x)])
  xrtrop only [hs, u, k.vol_lower hs]

lemma range_lower (hs : s.Mod z.u) (f : z.X s ⟶ₕ z.X s)
    (h : (k.bank s).Budget z.u (k.bank s) f 0) :
    -(3*k.tax s) ≤ₐ[z.u.v] (k.bank s).d f.range := by
  have g := h.grade ⊤ ⊥
  simp [Hom.pass, Hom.stop] at g
  rtrop only [g, k.d_upper hs f.ker, k.vol_lower hs]
