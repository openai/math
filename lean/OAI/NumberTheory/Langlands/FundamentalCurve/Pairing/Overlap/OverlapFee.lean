module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.OverlapHereditary

/-!
# Heredity criterion via a transfer fee

Use a rectangular cost, such as for factoring a map through an inclusion
of a subobject. Subadditivity propagates bounded fees from matching
vertices of squares to arbitrary fixed lattice expressions in them.
Use only the base and last corner as targets of the return map;
these two needn't be the same return map.
For quotient, apply this to the order dual.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open Filter Topology

lemma Tiny.const (a : ℝ) : Tiny (fun _ => a) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

variable {L M : Type*} [Lattice L] [Lattice M]

namespace Meter

def tent (a b c : L) := (a ⊔ b) ⊓ (a ⊔ c)

lemma touch_gain (m : Meter L) (a b c : L) :
    m.touch a b c = m.gain a (tent a b c) := by
  have h : a ≤ tent a b c := le_inf le_sup_left le_sup_left
  rw [gain, sup_eq_right.mpr h]; rfl

namespace Grid
variable {m : Meter L} {m' : Meter M}

structure Coupling (g : m.Grid) (g' : m'.Grid) where
  fee : M → L → ℝ
  inf (a b c d) : fee (a ⊓ b) (c ⊓ d) ≤ fee a c + fee b d
  sup (a b c d) : fee (a ⊔ b) (c ⊔ d) ≤ fee a c + fee b d
  b (n) : fee (g'.B n) (g.B n) = fee g'.A g.A
  c (n) : fee (g'.C n) (g.C n) = fee g'.A g.A
  r : ℝ
  back (x y) : m'.gain g'.A x ≤ fee x y + m.gain g.A y + r
  far (n x y) : m'.gain (g'.D n) x ≤ fee x y + m.gain (g.D n) y + r

variable {g : m.Grid} {g' : m'.Grid}

lemma Coupling.touch (f : g.Coupling g') (h : Tiny g.I) : Tiny g'.I := by
  refine ((Tiny.const (4 * f.fee g'.A g.A) |>.add h).add (.const f.r)).mono
    (fun _ => m'.touch_nonneg ..) fun n => ?_
  rw [I,I,touch_gain,touch_gain]
  apply le_trans (f.back _ (tent g.A (g.B n) (g.C n)))
  gcongr
  unfold tent
  apply le_trans (f.inf ..)
  apply le_trans (add_le_add (f.sup ..) (f.sup ..))
  rw [f.b,f.c]
  linarith

lemma flip_j (g : m.Grid) (n) :
    g.flip.J n = m.gain (g.D n) (g.A ⊓ g.B n ⊓ g.C n) := m.flip_gain _ _

lemma Coupling.corner (f : g.Coupling g') (h : Tiny g.flip.J) : Tiny g'.flip.J := by
  refine ((Tiny.const (3 * f.fee g'.A g.A) |>.add h).add (.const f.r)).mono
    (fun _ => m'.flip.gain_nonneg ..) fun n => ?_
  rw [flip_j, flip_j]
  apply le_trans (f.far _ _ (g.A ⊓ g.B n ⊓ g.C n))
  gcongr
  apply le_trans (f.inf ..)
  apply le_trans (add_le_add (f.inf ..) le_rfl)
  rw [f.b,f.c]
  linarith

lemma Coupling.sharp (f : g.Coupling g') (h : g.Sharp) : g'.Sharp := by
  rw [sharp_iff, g.flip.tiny_iff] at h
  rw [sharp_iff, g'.flip.tiny_iff]
  exact ⟨f.touch h.1,f.corner h.2⟩

end Grid
end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
