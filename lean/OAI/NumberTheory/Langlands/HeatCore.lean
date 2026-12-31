module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.On.FormLat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.HeatTail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System.Bundle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Term
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Arithmetic local comparison

The normalized child price on a unit pencil is tested just by poles
of powers of the unit multiplied once by the kernel-cutting operator.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology FundamentalCurve Trop System
open scoped Ac

variable {k S T : Type} [Field k] [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

lemma pencil_sent (i : S →ₐ[k] T) (u : S) :
    (pencil k u).map i = pencil k (i u) := by
  apply System.sub_injective
  simp [Submodule.map_span,Set.image_insert_eq]

namespace ArithmeticIntersections.Arith.Form

variable {R : Arith} {X : R.G} {L : Form X} {ℓ : R.TorsionLength}
    {s : k →+* R.k} {α : S →ₐ[k] R.End s X}
    {Y : System k S}

lemma On.paid (h : L.On α) (A B : L.Component) (u : S) :
    A.val.PaidArrow B.val (KEnd.hom (α u)) :=
  A.paid.symm.change B.paid.symm (h.rat u)

lemma op_mul (α : S →ₐ[k] R.End s X) (a b : S) :
    KEnd.hom (α (a*b)) = KEnd.hom (α b) ≫ₐ KEnd.hom (α a) := by rw [map_mul]; rfl

lemma op_one (α : S →ₐ[k] R.End s X) :
    KEnd.hom (α 1) = aid X := by rw [map_one]; rfl

lemma On.act_integral (h : L.On α) (t : ℓ.Tariff) (A : L.Component)
    {y} (hy : y ∈ Y.sub) :
    A.val.Integral ((h.lat t).act Y A).val (KEnd.hom (α y)) := by
  have := (h.lat t).act_binds Y A hy
  rw [h.binds] at this
  exact this

lemma On.act_ge (h : L.On α) (t : ℓ.Tariff) (A : L.Component) (hy : 1 ≤ Y) :
    A.val ≤ ((h.lat t).act Y A).val := by
  have := (h.lat t).act_mono_system hy A
  rw [LatticeData.act_one] at this; exact this

lemma On.act_out (h : L.On α) (t : ℓ.Tariff) (hy : Y.Bundle) (A : L.Component)
    (B : Form X) (b : S)
    (hi : ∀ y ∈ Y.sub, A.val.Integral B (KEnd.hom (α (b*y)))) :
    (((h.lat t).act Y A).val).Integral B (KEnd.hom (α b)) := by
  induction hy generalizing A b with
  | one =>
    rw [LatticeData.act_one]
    simpa using hi 1 (System.Bundle.one_mem .one)
  | unit u =>
    rw [LatticeData.act_pencil]
    apply Integral.of_lub (Component.isLUB_val_sup ..)
    · simpa using hi 1 (Submodule.subset_span (by simp))
    rw [h.val_perm]
    have := hi (u:S) (Submodule.subset_span (by simp))
    rw [op_mul] at this
    rw [← KEnd.isoOf_hom] at this
    simpa only [IsoA.inv_hom_seq] using (integral_reframe_inv A.val (KEnd.isoOf α u)).seq this
  | mul _ _ ih jh =>
    rw [LatticeData.act_mul]
    exact ih _ _ fun x hx => jh A _ fun y hy => by
      rw [mul_assoc]; exact hi _ (Submodule.mul_mem_mul hx hy)

lemma sendBundle (i : S →ₐ[k] T) (hy : Y.Bundle) : (Y.map i).Bundle := by
  induction hy with
  | one => rw [System.map_one]; exact .one
  | unit u => rw [pencil_sent]; exact .unit (Units.map i.toMonoidHom u)
  | mul _ _ ih jh => rw [System.map_mul]; exact ih.mul jh

variable {β : T →ₐ[k] R.End s X} (i : S →ₐ[k] T)

/-- Price reading by root. -/
@[expose]
def ReadsRate (L : Form X) (α : S →ₐ[k] R.End s X) (p : Trop k S →+ ℝ) :=
  ∀ u : Sˣ,
    Tendsto (fun n : ℕ => (L.meter s).height (α (u^(2^n : ℕ):S)) / 2^n)
      atTop (𝓝 (p (pair k (u:S))))

/-- Price bound test in quotient cut by b. -/
@[expose]
def CutRate (L : Form X) (α : S →ₐ[k] R.End s X) (b : S) (q : Trop k S →+ ℝ) :=
  ∀ (u : Sˣ) (d c : ℝ),
    (∀ m : ℕ, (L.meter s).height (α (b*u^m)) ≤ m*d+c) →
    q (pair k (u:S)) ≤ d

lemma On.low_unit (h : L.On α) (g : ℓ.FullTariff) (u : Sˣ) :
    Tendsto (fun n : ℕ => (L.meter s).height (α ((u:S) ^ (2^n:ℕ))) / 2^n)
      atTop (𝓝 ((h.lat g.toTariff).low (pencil k (u:S)))) := by
  let w := h.lat g.toTariff
  refine (w.tendsto_pencil u L.base).congr fun n => ?_
  congr 1
  rw [LatticeData.gain,w.act_pencil]
  change w.δ L.base (w.perm _ L.base) = _
  rw [h.delta_perm,g.full,Units.val_pow_eq_pow_val]
  rfl

lemma On.low_eq (h : L.On β) (g : ℓ.FullTariff) (p : Trop k S →+ ℝ)
    (hp : L.ReadsRate (β.comp i) p) (hy : Y.Bundle) :
    (h.lat g.toTariff).low (Y.map i) = p Y.term := by
  induction hy with
  | one => simp
  | unit u =>
    rw [pencil_sent,System.term_pencil]
    refine tendsto_nhds_unique (h.low_unit g (Units.map i.toMonoidHom u))
      ((hp u).congr (fun n => ?_))
    rw [AlgHom.comp_apply,map_pow]
    rfl
  | mul _ _ ih jh =>
    rw [System.map_mul,LatticeData.low_mul,ih,jh,System.term_mul,map_add]

lemma On.out_iter (h : L.On α) (A B : L.Component) (hl : A.val ≤ B.val)
    (u b : S) (hi : A.val.Integral B.val (KEnd.hom (α u))) :
    let U := (KEnd.hom (α b)).ker
    ∃ c : ℝ, ∀ m : ℕ, (L.meter s).height (α (b * u^m)) ≤
      m * ((B.val.outDeg U - A.val.outDeg U) / R.rank X) + c := by
  intro U
  let f m := KEnd.hom (α (b * u^m))
  let D := A.val.bill L (f 0)
  let J := L.bill A.val (aid _)
  refine ⟨(J+D) / R.rank X, fun m => ?_⟩
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (R.rank_nonneg _)
  have it : A.val.bill L (f m) ≤ m * (B.val.outDeg U - A.val.outDeg U) + D := by
    refine bill_le_out_iter hl _ hi ((h.paid A L.base b).ker)
      f (fun _ => h.paid A L.base _) (fun _ => h.paid B L.base _) ?_ ?_ m
    · intro n; dsimp [f]
      rw [mul_comm,op_mul]; exact Mor.ker_le_seq ..
    · intro n; dsimp [f]
      rw [pow_succ,← mul_assoc, op_mul]
  have k : L.bill L (f m) ≤ J + A.val.bill L (f m) := by
    simpa only [Mor.aid_seq] using! A.paid.symm.bill_seq (h.paid A L.base (b*u^m))
  exact k.trans ((add_le_add le_rfl it).trans_eq (add_left_comm ..))

lemma On.cut_le (h : L.On β) (t : ℓ.Tariff) (q : Trop k S →+ ℝ) (b : S)
    (hq : L.CutRate (β.comp i) b q) (hy : Y.Bundle) (A : L.Component) :
    let U := (KEnd.hom (β (i b))).ker
    q Y.term ≤ (((h.lat t).act (Y.map i) A).val.outDeg U - A.val.outDeg U) / R.rank X := by
  intro U
  induction hy generalizing A with
  | one => simp
  | mul _ _ ih jh =>
    rw [System.map_mul,LatticeData.act_mul,System.term_mul,map_add]
    exact (add_le_add (ih _) (jh A)).trans_eq (by rw [← add_div, sub_add_sub_cancel])
  | unit u =>
    rw [pencil_sent,System.term_pencil]
    have ge : (1 : System k T) ≤ pencil k (i u) :=
      (System.Bundle.unit (Units.map i.toMonoidHom u)).one_le
    obtain ⟨c,hc⟩ := h.out_iter A _ (h.act_ge t A ge) (i u) (i b)
      (h.act_integral t A (Submodule.subset_span (by simp)))
    exact hq u _ c fun m => by rw [AlgHom.comp_apply,map_mul,map_pow]; exact hc m

lemma On.compare [R.Coherent] (h : L.On β) (g : ℓ.FullTariff) (hr : 0 < R.rank X)
    {Z : System k S} (b : S) (hy : Y.Bundle) (hz : Z.Bundle)
    (hh : ∀ y ∈ Y.sub, ∃ z ∈ Z.sub, β (i (b*y)) = β (i z))
    (p : Trop k S →+ ℝ) (hp : L.ReadsRate (β.comp i) p)
    (q : ℕ → Trop k S →+ ℝ) (hq : ∀ n, L.CutRate (β.comp i) (b^n) (q n))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, q n Y.term ≤ p Z.term + ε := by
  let t := g.toTariff
  let w := h.lat t
  have ht : w.low (Z.map i) < p Z.term + ε/2 :=
    (h.low_eq i g p hp hz).trans_lt (lt_add_of_pos_right _ (half_pos he))
  obtain ⟨A,hA⟩ := exists_lt_of_ciInf_lt ht
  let AY := w.act (Y.map i) A
  let AZ := w.act (Z.map i) A
  have hZ : (AZ.val.deg - A.val.deg) / R.rank X ≤ p Z.term + ε/2 := by
    rw [LatticeData.gain,h.full_deg g,h.full_deg g,← sub_div, sub_sub_sub_cancel_right] at hA
    exact hA.le
  let f := KEnd.hom (β (i b))
  have hf : AY.val.Integral AZ.val f := by
    apply h.act_out t (sendBundle i hy)
    rintro _ ⟨y,hy,rfl⟩
    change A.val.Integral AZ.val (KEnd.hom (β (i b * i y)))
    obtain ⟨z,hz,he⟩ := hh y hy
    rw [← map_mul, he]
    exact h.act_integral t A ⟨z,hz,rfl⟩
  let U (n : ℕ) := (KEnd.hom (β (i (b^n)))).ker
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n
    unfold U
    rw [pow_succ',map_mul,op_mul]
    exact Mor.ker_le_seq ..
  have hs (n : ℕ) : U (n+1) = f.pull (U n) := by
    unfold U; rw [pow_succ,map_mul,op_mul,Mor.ker_seq]
  filter_upwards [tail_bound
    (h.act_ge t A (sendBundle i hy).one_le)
    (h.act_ge t A (sendBundle i hz).one_le)
    hf U hm hs (fun _ => (h.paid A A _).ker) _ (mul_pos (half_pos he) hr)] with n hn
  refine (h.cut_le i t _ _ (hq n) hy A).trans ?_
  rw [div_le_iff₀ hr] at hZ ⊢
  exact hn.trans ((add_le_add hZ le_rfl).trans_eq
    (by rw [← add_mul,add_assoc,add_halves]))

theorem compare [R.Coherent] (g : ℓ.FullTariff) (hr : 0 < R.rank X)
    (hm : (L.meter s).Regular) (hα : ∀ a, (L.meter s).rat (α a))
    {Z : System k S} (b : S) (hy : Y.Bundle) (hz : Z.Bundle)
    (hh : ∀ y ∈ Y.sub, ∃ z ∈ Z.sub, α (b*y) = α z)
    (p : Trop k S →+ ℝ) (hp : L.ReadsRate α p)
    (q : ℕ → Trop k S →+ ℝ) (hq : ∀ n, L.CutRate α (b^n) (q n))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, q n Y.term ≤ p Z.term + ε := by
  let r := Reading.fixed α
  have ok : r.OK (L.meter s) := Reading.ok_fixed hα
  have h : L.On (r.localize.eval 0) := ⟨ok.localize.rat 0, ok.manyUnits⟩
  have hx : (r.localize.eval 0).comp r.inc = α := AlgHom.ext (r.localize_inc 0)
  apply h.compare r.inc g hr b hy hz _ p _ q _ ε he
  · intro y hy
    obtain ⟨z,hz,hz'⟩ := hh y hy
    exact ⟨z,hz,by rw [r.localize_inc,r.localize_inc]; exact hz'⟩
  · rw [hx]; exact hp
  · rw [hx]; exact hq
