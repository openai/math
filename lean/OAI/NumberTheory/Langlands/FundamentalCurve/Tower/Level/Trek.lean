module

public import OAI.NumberTheory.Langlands.TrailOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Within.Distance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Trek algebra: trails with transverse budgets
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

public section

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X Y Z V : L.H.Bundle} {p q : L.CompactPt → ℝ}

variable {r s : L.CompactPt → ℝ} {i : IsoA X.gen Y.gen} {a b : ℝ}

namespace Trek

lemma rank (_h : L.Trek X Y p q a i) : X.rank = Y.rank :=
  L.H.rank_iso i

lemma debit (h : L.Trek X Y p q a i) :
    L.transverse.debit X Y i.hom + L.transverse.debit Y X i.inv ≤ a * X.rank :=
  h.cost

lemma mono (h : L.Trek X Y p q a i) (hp : r ≤ p) (hq : s ≤ q) (ha : a ≤ b) :
    L.Trek X Y r s b i :=
  ⟨h.hom.mono hp,h.inv.mono hq,h.cost.trans (mul_le_mul_of_nonneg_right ha (L.H.rank_nonneg _))⟩

lemma within (h : L.Trek X Y p q a i) (hx : 0 < X.rank) :
    L.transverse.Within X.form Y.form i a := by
  constructor
  · apply L.transverse.pole_lt_top.mp
    rw [L.transverse.pole_eq h.hom.rat]
    exact ENNReal.ofReal_lt_top
  · rw [L.transverse.pole_eq h.hom.rat,L.transverse.pole_eq h.inv.rat,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (L.transverse.debit_nonneg h.hom.rat),
      ENNReal.toReal_ofReal (L.transverse.debit_nonneg h.inv.rat)]
    exact (div_le_iff₀ hx).mpr h.debit

lemma nonneg (h : L.Trek X Y p q a i) (hx : 0 < X.rank) : 0 ≤ a :=
  (h.within hx).nonneg

lemma symm (h : L.Trek X Y p q a i) : L.Trek Y X q p a i.symm := by
  refine ⟨h.inv,h.hom,?_⟩
  rw [← h.rank,add_comm]
  exact h.cost

lemma of_bundle [L.WindowDepth] (X Y : L.H.Bundle) (e : IsoA X.obj Y.obj) :
    L.Trek X Y 0 0 0 (X.mapIso Y e) := by
  have hi := X.integral_map Y e.hom
  have hj := Y.integral_map X e.inv
  refine ⟨trail_of_integral hi,trail_of_integral hj,?_⟩
  change L.transverse.debit X Y (X.map Y e.hom) + L.transverse.debit Y X (Y.map X e.inv) ≤ _
  rw [L.transverse.debit_zero hi,L.transverse.debit_zero hj,zero_mul,add_zero]

lemma refl [L.WindowDepth] (X : L.H.Bundle) : L.Trek X X 0 0 0 (.refl _) := by
  have h := of_bundle X X (.refl _)
  have he : X.mapIso X (.refl _) = .refl _ := IsoA.ext X.map_aid
  rwa [he] at h

variable [Spot B.R]

lemma trans (h : L.Trek X Y p q a i) {j} (k : L.Trek Y Z r s b j) :
    L.Trek X Z (p+r) (q+s) (a+b) (i.trans j) := by
  refine ⟨h.hom.seq k.hom, (k.inv.seq h.inv).mono (add_comm ..).le,?_⟩
  apply (add_le_add (L.transverse.debit_seq h.hom.rat k.hom.rat)
    (L.transverse.debit_seq k.inv.rat h.inv.rat)).trans
  rw [add_mul]
  have kd := k.debit
  rw [← h.rank] at kd
  linarith only [h.debit,kd]

variable [L.WindowDepth]

lemma wr (h : L.Trek X Y p q a i) (Z : L.H.Bundle) :
    L.Trek (X.tensor Z) (Y.tensor Z) p q a (i.tensor (.refl _)) := by
  refine ⟨(h.hom.tensor (refl Z).hom).mono (add_zero _).ge,
    (h.inv.tensor (refl Z).inv).mono (add_zero _).ge, ?_⟩
  change L.transverse.debit (X.tensor Z) (Y.tensor Z) (i.hom ▷ₐ Z.gen) +
    L.transverse.debit (Y.tensor Z) (X.tensor Z) (i.inv ▷ₐ Z.gen) ≤ _
  have e : (X.tensor Z).rank = X.rank * Z.rank := L.H.rank_tensor ..
  rw [L.transverse.debit_wr h.hom.rat,L.transverse.debit_wr h.inv.rat,← mul_add,
    e,← mul_assoc,mul_comm (_ * X.rank)]
  exact mul_le_mul_of_nonneg_left h.debit (L.H.rank_nonneg _)

lemma wl (h : L.Trek X Y p q a i) (Z : L.H.Bundle) :
    L.Trek (Z.tensor X) (Z.tensor Y) p q a ((IsoA.refl _).tensor i) := by
  refine ⟨((refl Z).hom.tensor h.hom).mono (zero_add _).ge,
    ((refl Z).inv.tensor h.inv).mono (zero_add _).ge, ?_⟩
  change L.transverse.debit (Z.tensor X) (Z.tensor Y) (Z.gen ◁ₐ i.hom) +
    L.transverse.debit (Z.tensor Y) (Z.tensor X) (Z.gen ◁ₐ i.inv) ≤ _
  have e : (Z.tensor X).rank = Z.rank * X.rank := L.H.rank_tensor ..
  rw [L.transverse.debit_wl h.hom.rat,L.transverse.debit_wl h.inv.rat,← mul_add,e,
    mul_left_comm a]
  exact mul_le_mul_of_nonneg_left h.debit (L.H.rank_nonneg _)

lemma tensor (h : L.Trek X Y p q a i) {j} (k : L.Trek Z V r s b j) :
    L.Trek (X.tensor Z) (Y.tensor V) (p+r) (q+s) (a+b) (i.tensor j) := by
  have e : i.tensor j = (i.tensor (.refl _)).trans ((IsoA.refl _).tensor j) := by
    apply IsoA.ext
    change i.hom ⊗ₐ j.hom = i.hom ⊗ₐ aid _ ≫ₐ aid _ ⊗ₐ j.hom
    rw [← tMap_seq,Mor.seq_aid,Mor.aid_seq]
  rw [e]
  exact (h.wr Z).trans (k.wl Y)

end Trek

namespace Move

lemma pos (h : L.Move X Y p q a) : 0 < X.rank := h.1

lemma rank (h : L.Move X Y p q a) : X.rank = Y.rank := h.2.choose_spec.rank

lemma nonneg (h : L.Move X Y p q a) : 0 ≤ a := h.2.choose_spec.nonneg h.pos

lemma mono (h : L.Move X Y p q a) (hq : q ≤ s) (ha : a ≤ b) : L.Move X Y p s b := by
  obtain ⟨hx,i,hi⟩ := h
  exact ⟨hx,i,hi.mono (sub_le_sub_left hq _) (sub_le_sub_left hq _) ha⟩

lemma symm (h : L.Move X Y p q a) : L.Move Y X (-p) q a := by
  obtain ⟨hx,i,hi⟩ := h
  exact ⟨hx.trans_eq hi.rank, i.symm, by rw [neg_neg]; exact hi.symm⟩

lemma of_bundle [L.WindowDepth] {X Y : L.H.Bundle} (hx : 0 < X.rank) (e : IsoA X.obj Y.obj) :
    L.Move X Y 0 0 0 :=
  ⟨hx,X.mapIso Y e,by rw [neg_zero,sub_self]; exact Trek.of_bundle X Y e⟩

lemma trans [Spot B.R] (h : L.Move X Y p q a) (k : L.Move Y Z r s b) :
    L.Move X Z (p+r) (q+s) (a+b) := by
  obtain ⟨hx,i,hi⟩ := h
  obtain ⟨-,j,hj⟩ := k
  refine ⟨hx,i.trans j,?_⟩
  rw [add_sub_add_comm,neg_add,add_sub_add_comm (-p)]
  exact hi.trans hj

variable [Spot B.R] [L.WindowDepth]

lemma tensor (h : L.Move X Y p q a) (k : L.Move Z V r s b) :
    L.Move (X.tensor Z) (Y.tensor V) (p+r) (q+s) (a+b) := by
  obtain ⟨hx,i,hi⟩ := h
  obtain ⟨hz,j,hj⟩ := k
  have rk : (X.tensor Z).rank = X.rank * Z.rank := L.H.rank_tensor ..
  refine ⟨rk.symm ▸ mul_pos hx hz,i.tensor j,?_⟩
  rw [add_sub_add_comm,neg_add,add_sub_add_comm (-p)]
  exact hi.tensor hj

lemma wr (h : L.Move X Y p q a) {Z : L.H.Bundle} (hz : 0 < Z.rank) :
    L.Move (X.tensor Z) (Y.tensor Z) p q a := by
  simpa only [add_zero] using h.tensor (of_bundle hz (.refl _))

lemma post (h : L.Move X Y p q a) (e : IsoA Y.obj Z.obj) :
    L.Move X Z p q a := by
  simpa only [add_zero] using h.trans (of_bundle (h.pos.trans_eq h.rank) e)

lemma pre (h : L.Move X Y p q a) (e : IsoA Z.obj X.obj) :
    L.Move Z Y p q a := by
  simpa only [neg_neg] using (h.symm.post e.symm).symm

end Move
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
