module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Key.Passive
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Gauge.Box
import OAI.NumberTheory.Langlands.ED.Scalar.GenericTarget
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-!
# Build the mixed gauge

Products of devices are devices for the common frame. If the other
factor is passive, get a particularly simple splitting formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve ED Scope

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {R : Arith}
  {k : Type} [Field k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  {X : C} (P : S.Paint R)
  [Division] [Algebra K0 k]
  {d d' : Type} [Fintype d] [Fintype d'] {Y : C}
  {B' L : Type} [CommRing B'] [Algebra k B'] [CommRing L] [Algebra k L]
  {p : Framed k d B} {q : Key k₀ B S X}
  {p' : Framed k d' B'} {q' : Key k₀ B' S Y}
  {m : Framed k (d ⊕ d') L} {r : Key k₀ L S (X ⊗ₒ Y)}

variable {P}

namespace Device

omit [Algebra K0 k] in
theorem based_iff (a : Device P X d) :
    a.g.Based ↔ Bundle.Rat (a.A 0) (P.bundle X) (a.g.e 0).hom :=
  ((Form.pole_hom_finite ..).symm.trans Bundle.pole_lt_top)

variable {a : Device P X d} {b : Device P Y d'}

theorem based_of_product {c : Device P (X ⊗ₒ Y) (d ⊕ d')}
    (h : ProductAt c (Width.sum 0 0) (a.g.e 0) (b.g.e 0))
    (ha : a.g.Based) (hb : b.g.Based) : c.g.Based := by
  rw [Width.sum_zero_zero] at h
  obtain ⟨i,e⟩ := h
  rw [based_iff] at ha hb
  rw [based_iff, e, seq_genT_mul]
  exact (Bundle.rat_map _ _ i.hom).seq ((ha.tensor hb).seq (Bundle.rat_map ..))

variable [Division.Laws] [PencilExtension.{0}]

theorem box (mix : Blend r m q p q' p')
    (ha : a.Mounts q p) (hb : b.Mounts q' p') :
    ∃ c : Device P (X ⊗ₒ Y) (d ⊕ d'), c.Mounts r m ∧
      ∀ W V, ProductAt c (Width.sum W V) (a.g.e W) (b.g.e V) := by
  have s := ink_valid P k₀
  have hh := ha.horiz.cross s hb.horiz
  have hbox := ha.horiz.product_cross s hb.horiz
  obtain ⟨l⟩ := hbox.splits
  have eff := s.effective_generic
  obtain ⟨g,reads,eq⟩ := a.g.extend_box (Z := P.bundle _) b.g l
    ((P.F.seq R.genT).mul X Y) eff
    (hh.pencil.post eff (ink P k₀).preserves_gen) m (r.action P)
    (r.gen_scal P) (by
      intro _ _ _ _ u v
      rw [ha.reads, hb.reads]
      change _ = _ ≫ₐ P.arr (r.op _)
      rw [mix]
      exact P.eval.mul_nat _ _)
  let c : Device P (X ⊗ₒ Y) (d ⊕ d') := ⟨_, g⟩
  have prod W V : ProductAt c (Width.sum W V) (a.g.e W) (b.g.e V) :=
    ⟨l.iso trivial trivial, congrArg IsoA.hom (eq W V)⟩
  exact ⟨c, ⟨hh, based_of_product (prod ..) ha.based hb.based, reads⟩, prod⟩

theorem left (mix : Blend r m q p q' p')
    (ha : a.Mounts q p)
    (hb : q'.Passive P) (hy : 0 < (P.bundle Y).rank) :
    ∃ c : Device P (X ⊗ₒ Y) (d ⊕ d'), c.Mounts r m ∧ a.LeftSplit c :=
  box mix ha (hb.mounts _ hy)

theorem right (mix : Blend r m q p q' p')
    (ha : q.Passive P) (hx : 0 < (P.bundle X).rank)
    (hb : b.Mounts q' p') :
    ∃ c : Device P (X ⊗ₒ Y) (d ⊕ d'), c.Mounts r m ∧ b.RightSplit c :=
  box mix (ha.mounts _ hx) hb

end Device

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
