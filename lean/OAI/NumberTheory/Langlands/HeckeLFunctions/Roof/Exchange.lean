module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Lamp
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Payment
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Joint
import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Loss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rat

/-!
# Transport of prices
-/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve
open scoped Ac

variable {k : Type} [Field k] {R S : Arith}

section based
variable {N : Ac.{0}} [Tensor N] {F : TFun N R.B} {G : TFun N S.B}

public theorem exchange_bring (s : k →+* Mor (tUnit N) (tUnit N))
    (m : BasedTMap F G) (A : R.Bundle)
    (c : ℝ) (hc : 0 ≤ c)
    (hr : ∀ X, S.rank (m.g X) = R.rank X)
    (hd : ∀ X, S.deg (m.c X) = c * R.deg X) :
    Exchange A (m.bundle A) c (bring s m A) where
  nonneg := hc
  pos := by change _ → 0 < S.rank (m.g _); rw [hr]; exact id
  reflects :=
    endK_reflects _ _ _ ((AF.scales_one_iff.mpr ⟨m.exactG, hr⟩).faithful zero_lt_one)
  rat _ hx := m.rat hx
  bound := by
    refine ⟨0, fun x hx => ?_⟩
    change |(_ / S.rank (m.g A.gen)) - c * (_ / R.rank A.gen)| ≤ _
    rw [hr, bring, endK_apply, map_pole _ hx c hd, mul_div_assoc, sub_self, abs_zero]

end based

public theorem spectator_pole [HavePricing]
    {A B : R.Bundle} {f : Mor A.gen B.gen} (hf : A.Rat B f) (W : R.Bundle) :
    ((A.tensor W).form.pole (B.tensor W).form (f ▷ₐ W.gen)).toReal =
      (A.form.pole B.form f).toReal * R.rank W.gen := by
  obtain ⟨ℓ, g⟩ := HavePricing.full R
  rw [← Bundle.tensor_form, ← Bundle.tensor_form, ← g.full,
    g.whisker (Bundle.pole_lt_top.mpr hf), g.full, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (R.rank_nonneg _)]

public theorem exchange_spec [HavePricing] (s : k →+* R.k)
    (A W : R.Bundle) (h : 0 < W.rank) :
    Exchange A (A.tensor W) 1 (KEnd.left (R.genericScalar s) A.gen W.gen) where
  nonneg := zero_le_one
  pos := by
    intro hp
    change 0 < R.rank (A.gen ⊗ₒ W.gen)
    rw [R.rank_tensor]
    exact mul_pos hp h
  reflects :=
    endK_reflects (tRight W.gen) (s := R.genericScalar s) (t := R.genericScalar s)
      (fun a X => KTensor.left ..) A.gen ((tRight_scales _).faithful h)
  rat _ hx := hx.wr _
  bound := by
    refine ⟨0, fun x hx => ?_⟩
    change |(_ / R.rank (A.gen ⊗ₒ W.gen)) - 1 * (_ / R.rank A.gen)| ≤ _
    change 0 < R.rank W.gen at h
    rw [KEnd.hom_left, spectator_pole hx, R.rank_tensor, mul_div_mul_right _ _ h.ne',
      one_mul, sub_self, abs_zero]

variable {A B C : R.Bundle} {e : IsoA A.gen B.gen}

private noncomputable def p (A B : R.Bundle) (x) :=
  (A.form.pole B.form x).toReal

private theorem triangle {x y} (hx : A.Rat B x) (hy : B.Rat C y) :
    p A C (x ≫ₐ y) ≤ p A B x + p B C y := by
  have h := (Bundle.pole_lt_top.mpr hx).ne
  have g := (Bundle.pole_lt_top.mpr hy).ne
  rw [p, p, p, ← ENNReal.toReal_add h g]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h, g⟩) (Form.pole_seq ..)

private theorem lower {x} (he : A.Rat B e.hom) (hx : A.Rat A x) :
    p B B (e.inv ≫ₐ x ≫ₐ e.hom) - p A A x ≤ p A B e.hom + p B A e.inv := by
  linarith [triangle he.inv (hx.seq he), triangle hx he]

private theorem upper {x} (he : A.Rat B e.hom) (hx : A.Rat A x) :
    |p B B (e.inv ≫ₐ x ≫ₐ e.hom) - p A A x| ≤ p A B e.hom + p B A e.inv := by
  refine abs_le'.mpr ⟨lower he hx, ?_⟩
  rw [neg_sub, add_comm]
  simpa using lower (e := e.symm) he.inv (he.inv.seq (hx.seq he))

public theorem exchange_conj (s : k →+* R.k) (he : A.Rat B e.hom) :
    Exchange A B 1 (KEnd.conj (R.genericScalar s) e).toAlgHom where
  nonneg := zero_le_one
  pos := by
    change 0 < R.rank A.gen → 0 < R.rank B.gen
    rw [R.rank_iso e]
    exact id
  reflects := by
    let g := KEnd.conj (R.genericScalar s) e
    refine ⟨g.injective, fun x hx => ?_⟩
    rw [← g.symm_apply_apply x]
    exact hx.map g.symm
  rat _ hx := he.inv.seq (hx.seq he)
  bound := by
    refine ⟨(p A B e.hom + p B A e.inv) / R.rank A.gen, fun x hx => ?_⟩
    change |(_ / R.rank B.gen) - 1 * (_ / R.rank A.gen)| ≤ _
    rw [one_mul, ← R.rank_iso e, ← sub_div, abs_div, abs_of_nonneg (R.rank_nonneg _)]
    exact div_le_div_of_nonneg_right (upper he hx) (R.rank_nonneg _)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

/-!
# Height pairing in independent positions

The comparison of internal height pairings also applies to points on
different carriers, paired by a joint action in tensor product. We spell
this out.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Act

open ArithmeticIntersections Arith FundamentalCurve Forms
open scoped Ac
open _root_.CategoryTheory

variable {k : Type} [Field k] {R : Arith} {s : k →+* R.k}
  {X Y Z : R.Bundle} {A B C : CommAlgCat.{0} k}

def couple (a : Act s X A) (b : Act s Y B) :
    Act s (X.tensor Y) (Meter.pairRing A B) where
  rep := Meter.joint ((KEnd.left ..).comp a.rep) ((KEnd.right ..).comp b.rep)
    (fun _ _ => KEnd.commute ..)
  rat z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact hx.add hy
    | tmul x y =>
      erw [Meter.joint, Algebra.TensorProduct.lift_tmul, KEnd.hom_mul]
      exact ((b.rat y).wl X).seq ((a.rat x).wr Y)

abbrev op (a : Act s X A) (x : A) : Mor X.gen X.gen :=
  KEnd.hom (a.rep x)

theorem left (a : Act s X A) (b : Act s Y B) (x : A) :
    (a.couple b).op (Meter.left A B x) = a.op x ▷ₐ Y.gen := by
  unfold op couple
  dsimp only
  erw [Meter.joint_left]
  rfl

theorem right (a : Act s X A) (b : Act s Y B) (y : B) :
    (a.couple b).op (Meter.right A B y) = X.gen ◁ₐ b.op y := by
  unfold op couple
  dsimp only
  erw [Meter.joint_right]
  rfl

variable [Points k]

/-- Height pairing in independent copies. -/
def pair (a : Act s X A) (b : Act s Y B) (p : Phi A) (q : Phi B) : ℝ :=
  (a.couple b).q.bil (Phi.map (Meter.left A B) p) (Phi.map (Meter.right A B) q)

variable [Uncountable k] [Points.HeightAPI k] [HavePricing]

/-- Read in any joint action, including after changing coefficients
(e.g. passing to inverse enlargement). -/
theorem read_pair (a : Act s X A) (b : Act s Y B) (c : Act s Z C)
    (i : A ⟶ C) (j : B ⟶ C)
    (e : IsoA (X.gen ⊗ₒ Y.gen) Z.gen) (he : (X.tensor Y).Rat Z e.hom)
    (hi : ∀ x, a.op x ▷ₐ Y.gen ≫ₐ e.hom = e.hom ≫ₐ c.op (i x))
    (hj : ∀ y, X.gen ◁ₐ b.op y ≫ₐ e.hom = e.hom ≫ₐ c.op (j y))
    (p q) : a.pair b p q = c.q.bil (Phi.map i p) (Phi.map j q) := by
  let g : Meter.pairRing A B ⟶ C :=
    CommAlgCat.ofHom (Meter.joint i.hom j.hom (fun _ _ => Commute.all ..))
  have li : Meter.left A B ≫ g = i := by
    ext; exact Meter.joint_left _ _ (fun _ _ => Commute.all ..) _
  have lj : Meter.right A B ≫ g = j := by
    ext; exact Meter.joint_right _ _ (fun _ _ => Commute.all ..) _
  have h := exchange_conj s he
  let d := h.take (a.couple b)
  have square : c.rep.comp g.hom = d.rep := by
    apply Meter.joint_ext
    · intro x
      apply KEnd.ext
      change c.op ((Meter.left A B ≫ g) x) =
        e.inv ≫ₐ (a.couple b).op (Meter.left A B x) ≫ₐ e.hom
      rw [li, left, hi, IsoA.inv_hom_seq]
    · intro y
      apply KEnd.ext
      change c.op ((Meter.right A B ≫ g) y) =
        e.inv ≫ₐ (a.couple b).op (Meter.right A B y) ≫ₐ e.hom
      rw [lj, right, hj, IsoA.inv_hom_seq]
  rw [pair, ← li, ← lj, Phi.map_comp, Phi.map_comp, ← c.bil_comp d g square]
  exact ((h.bil _ _ _).trans (one_mul _)).symm

theorem pair_symm (a : Act s X A) (b : Act s Y B) (p q) :
    a.pair b p q = b.pair a q p := by
  rw [read_pair a b (b.couple a) (Meter.right _ _) (Meter.left _ _) (tBraid ..)]
  · exact RatPSD.comm ..
  · rw [← Bundle.map_tBraid_hom]
    exact Bundle.rat_map ..
  · intro x; rw [right]; exact tBraid_nat ..
  · intro y; rw [left]; exact tBraid_nat ..

/-- May change carrier by rational iso, and extend coefficients. -/
theorem pair_change (a : Act s X A) (b : Act s Y B) (c : Act s Z C)
    (i : B ⟶ C) (e : IsoA Y.gen Z.gen) (he : Y.Rat Z e.hom)
    (hi : ∀ y, b.op y ≫ₐ e.hom = e.hom ≫ₐ c.op (i y)) (p q) :
    a.pair b p q = a.pair c p (Phi.map i q) := by
  rw [read_pair a b (a.couple c) (Meter.left _ _) (i ≫ Meter.right _ _)
    ((IsoA.refl _).tensor e), Phi.map_comp]
  · rfl
  · exact he.wl _
  · intro x
    rw [left, IsoA.tensor_hom, ← tMap_seq, ← tMap_seq]
    simp
  · intro y
    rw [ConcreteCategory.comp_apply, right, IsoA.tensor_hom, ← tMap_seq, ← tMap_seq, hi]
    simp

theorem pair_spec (a : Act s X A) (b : Act s Y B) (W : R.Bundle) (h : 0 < W.rank) (p q) :
    a.pair ((exchange_spec s Y W h).take b) p q = a.pair b p q := by
  have m := exchange_spec s (X.tensor Y) W h
  have he : ((X.tensor Y).tensor W).Rat (X.tensor (Y.tensor W))
      (tAssoc X.gen Y.gen W.gen).hom := by
    rw [← Bundle.map_tAssoc_hom]
    exact Bundle.rat_map ..
  rw [read_pair a _ (m.take (a.couple b)) (Meter.left _ _) (Meter.right _ _)
    (tAssoc ..).symm he.inv, m.bil, one_mul]
  · rfl
  · intro x
    change a.op x ▷ₐ (Y.gen ⊗ₒ W.gen) ≫ₐ _ =
      _ ≫ₐ (a.couple b).op (Meter.left A B x) ▷ₐ W.gen
    rw [left, ← tMap_aid]
    exact tAssoc_inv_nat ..
  · intro y
    change _ = _ ≫ₐ (a.couple b).op (Meter.right A B y) ▷ₐ W.gen
    rw [right]
    exact tAssoc_inv_nat ..

variable {S : Arith} {N : Ac.{0}} [Tensor N] {F : TFun N R.B} {G : TFun N S.B}

/-- Scaling of the pairing under based transport. -/
theorem pair_bring (s : k →+* Mor (tUnit N) (tUnit N))
    (m : BasedTMap F G) (c : ℝ) (hc : 0 ≤ c)
    (hr : ∀ x, S.rank (m.g x) = R.rank x)
    (hd : ∀ x, S.deg (m.c x) = c * R.deg x)
    (a : Act (oil s F) X A) (b : Act (oil s F) Y B) (p q) :
    pair ((exchange_bring s m X c hc hr hd).take a)
      ((exchange_bring s m Y c hc hr hd).take b) p q = c * a.pair b p q := by
  have e := exchange_bring s m (X.tensor Y) c hc hr hd
  rw [read_pair _ _ (e.take (a.couple b)) (Meter.left _ _) (Meter.right _ _)
    (m.gT.mul ..) (m.rat_mul X Y), e.bil]
  · rfl
  · intro x
    change m.g.map (a.op x) ▷ₐ m.g Y.gen ≫ₐ _ = _ ≫ₐ m.g.map ((a.couple b).op (Meter.left A B x))
    rw [left, ← m.g.map_aid]
    exact m.gT.mul_nat ..
  · intro y
    change m.g X.gen ◁ₐ m.g.map (b.op y) ≫ₐ _ = _ ≫ₐ m.g.map ((a.couple b).op (Meter.right A B y))
    rw [right, ← m.g.map_aid]
    exact m.gT.mul_nat ..

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Act
