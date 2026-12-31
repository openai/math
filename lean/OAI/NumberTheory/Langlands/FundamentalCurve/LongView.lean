module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-! # Rank recovery in long windows and strong Sylvester inequality -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

namespace Scores

/-- At compact-place points, window ranks recover the total rank. -/
class LongView {M : Type} (s : Scores A M) : Prop where
  tendsto_rank {p f} : s.StrictAt (A.inc p) f →
    Tendsto (fun t => s.q (A.inc p) t f) atTop (𝓝 (s.rank f))

export LongView (tendsto_rank)

/-- Strong Sylvester (Frobenius) inequality. -/
class Sylvester {R : Type} [Mul R] (s : Scores A R) : Prop where
  sylvester (x y z) : s.rank (x*y) + s.rank (y*z) ≤ s.rank y + s.rank (x*y*z)

export Sylvester (sylvester)

variable (D : G.Region)

instance {M : Type} {s : Scores A M} [s.LongView] : (s.restrict D).LongView where
  tendsto_rank h := s.tendsto_rank h.of_restrict

instance {R : Type} [Mul R] {s : Scores A R} [s.Sylvester] : (s.restrict D).Sylvester where
  sylvester := s.sylvester

end Scores

namespace Wires

class LongView (W : Wires A k) : Prop where
  long {X Y : W.C} : (W.score (X := X) (Y := Y)).LongView

attribute [instance] LongView.long


class Sylvester (W : Wires A k) : Prop where
  sylvester {X Y Z T : W.C} (f : Mor X Y) (g : Mor Y Z) (h : Mor Z T) :
    W.score.rank (f ≫ₐ g) + W.score.rank (g ≫ₐ h) ≤
      W.score.rank g + W.score.rank (f ≫ₐ g ≫ₐ h)

export Sylvester (sylvester)

variable (D : G.Region) {W : Wires A k}

instance [W.LongView] : (W.restrict D).LongView where
  long {X Y} := inferInstanceAs (W.score.restrict D (M := Mor X Y)).LongView

instance [W.Sylvester] : (W.restrict D).Sylvester where
  sylvester := W.sylvester

namespace Frame

open Shadow

variable {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}

theorem Sound.cover3 (h : F.Sound) (x y z : d.R) :
    ∃ w f g e, F.put w f = x ∧ F.put w g = y ∧ F.put w e = z := by
  classical
  obtain ⟨a,hx⟩ := d.cover x
  obtain ⟨b,hy⟩ := d.cover y
  obtain ⟨c,hz⟩ := d.cover z
  obtain ⟨w,hw⟩ := P.exists_word (a ∪ b ∪ c)
  have ha : a ≤ w.rows := hw.symm ▸ (le_sup_left.trans le_sup_left)
  have hb : b ≤ w.rows := hw.symm ▸ (le_sup_right.trans le_sup_left)
  have hc : c ≤ w.rows := hw.symm ▸ le_sup_right
  obtain ⟨f,rfl⟩ := h.exists_put w (d.mono ha hx)
  obtain ⟨g,rfl⟩ := h.exists_put w (d.mono hb hy)
  obtain ⟨e,rfl⟩ := h.exists_put w (d.mono hc hz)
  exact ⟨_,_,_,_,rfl,rfl,rfl⟩

theorem Sound.cover2 (h : F.Sound) (x y : d.R) :
    ∃ w f g, F.put w f = x ∧ F.put w g = y := by
  obtain ⟨_,_,_,_,rfl,rfl,_⟩ := h.cover3 x y 0
  exact ⟨_,_,_,rfl,rfl⟩

namespace Good

variable (h : F.Good s)
include h

theorem longView [W.LongView] : s.LongView where
  tendsto_rank {p x} hx := by
    obtain ⟨w,f,rfl⟩ := h.toSound.cover x
    have hf := (h.pres w).strictAt_iff.mp hx
    simp only [(h.pres w).rank,(h.pres w).q _ hf]
    exact (W.score.tendsto_rank hf).mul_const _

theorem regular [W.Regular] : s.Regular where
  cont {x} hx := by
    obtain ⟨w,f,rfl⟩ := h.toSound.cover x
    have hf := (h.pres w).rat_iff.mp hx
    simp only [(h.pres w).strictAt_iff]
    exact ((Scores.Regular.cont hf).mul continuousOn_const).congr fun _ hp =>
      (h.pres w).q _ hp

theorem sylvester [W.Sylvester] : s.Sylvester where
  sylvester x y z := by
    obtain ⟨w,f,g,e,rfl,rfl,rfl⟩ := h.toSound.cover3 x y z
    simp only [← h.seq, (h.pres w).rank, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact W.sylvester ..) (h.pres w).pos.le


end Good
end Frame
end Wires

/-- Tangent ranks tend to total rank on the cocompact filter.
Not generally valid after restricting to a noncompact region. -/
class Scores.Compactifies {M : Type} (s : Scores A M) : Prop where
  tendsto_q0 {f} : s.Strict f →
    Tendsto (fun p => s.q p 0 f) (cocompact _) (𝓝 (s.rank f))

namespace Scores

export Compactifies (tendsto_q0)

end Scores

namespace Wires

class Compactifies (W : Wires A k) : Prop where
  compactifies {X Y : W.C} : (W.score (X := X) (Y := Y)).Compactifies

attribute [instance] Compactifies.compactifies

open Shadow

theorem Frame.Good.compactifies {W : Wires A k} [W.Compactifies]
    {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}
    (h : F.Good s) : s.Compactifies where
  tendsto_q0 {x} hx := by
    obtain ⟨w,f,rfl⟩ := h.toSound.cover x
    have hf := (h.pres w).strict_iff.mp hx
    simp only [(h.pres w).rank,(h.pres w).q _ (hf.strictAt _)]
    exact (W.score.tendsto_q0 hf).mul_const _


variable (D : G.Region) {W : Wires A k} {P : Pool W.Live} {d : Model k P}

@[expose, implicit_reducible] def Frame.restrict (F : W.Frame d) : (W.restrict D).Frame d where
  put := F.put

theorem Frame.Sound.restrict {F : W.Frame d} (h : F.Sound) : (F.restrict D).Sound where
  inj := h.inj
  mem := h.mem
  exists_put := h.exists_put
  aid := h.aid
  add := h.add
  seq := h.seq
  scalar := h.scalar
  pair := h.pair
  move := h.move
  same hw := by
    obtain ⟨e,he,t⟩ := h.same hw
    exact ⟨e,he.restrict D,t⟩

theorem Frame.Good.restrict {F : W.Frame d} {s : Scores A d.R} (h : F.Good s) :
    (F.restrict D).Good (s.restrict D) where
  toSound := h.toSound.restrict D
  pres w := (h.pres w).restrict D

