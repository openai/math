module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Transmit
public import OAI.NumberTheory.RankCircuits.DeskTheory.Probing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Spectrum Filter
open scoped Topology NumberField
open Flow (Test Read Ctx)

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {v : FinPlace K} {α β : Type}


namespace SpreadCap

variable {f : α → 𝓞 K} {z : α → ZMod v.1.val}

open scoped Pointwise in
lemma hit_tag [Finite α] {w : World S v.1 α} {F : Frame S} {b : Band}
    (hz : ∀ i, ‖v.2 (f i) - (z i).val‖ < 1)
    (tag : w.Tag F (F.slab b) v.2 1 f) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), w.Hit (bandLabel F b 1) 0 d (fun i => (z i).val) := by
  have t : Tendsto (b.b * ·) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul b.b)
  have e : Tendsto (fun d => Real.exp (-(b.b*d))) (𝓝[>] 0) (𝓝 1) := by
    simpa using t.neg.rexp
  filter_upwards [t.eventually (gt_mem_nhds (Real.log_pos
      (show 1 < (v.1.val:ℝ) by exact_mod_cast v.1.property.one_lt))),
    self_mem_nhdsWithin,
    eventually_all.mpr (fun i => e.eventually (lt_mem_nhds (hz i)))]
    with d hd pos h
  apply World.hit_of_deep (b := b.b*d) _
    (fun q m => by rw [zero_add]; exact mul_le_mul_of_nonneg_right m.2.le (le_of_lt pos))
  change W.Deep 1 _ (w.M.wact.e F (F.slab b) (w.x.wval (fun i => (z i).val)))
  rw [W.deep_ghost (j := 0) (by simpa using hd.le)]
  intro i hi
  obtain rfl : i = 0 := by omega
  rw [Function.iterate_zero_apply, w.M.ghost_e _ (F.slab_cell b),
    Model.Symbol.ghost_wval, zpow_zero, one_smul, one_mul]
  simp only [map_natCast]
  rw [← sub_zero (w.M.act.e _ _ _),
    ← (w.tag_one _ (F.slab_cell b) v.2 f).mp tag,
    ← map_sub, ← map_sub]
  refine (w.M.contraction _ (F.slab_cell b) _).trans (w.x.bound _ (Real.exp_pos _).le ?_)
  intro i
  rw [Pi.sub_apply,norm_sub_rev]
  exact (h i).le

lemma shrink (b : Band) (r : ℝ) (h : r < b.ell) :
    ∃ j : Band, j.Inside b ∧ r < j.ell := by
  have l : Tendsto (b.a + ·) (𝓝[>] (0:ℝ)) (𝓝 b.a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_add b.a)
  have u : Tendsto (b.b - ·) (𝓝[>] (0:ℝ)) (𝓝 b.b) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_sub b.b)
  obtain ⟨t,h,tlt,pos⟩ := ((((u.div l b.pos.ne').log (div_pos b.pos' b.pos).ne').eventually
    (lt_mem_nhds h)).and ((l.eventually_lt u b.lt).and self_mem_nhdsWithin)).exists
  change 0 < t at pos
  exact ⟨⟨_,_, add_pos b.pos pos, tlt⟩, ⟨lt_add_of_pos_right _ pos, sub_lt_self _ pos⟩, h⟩

def Saving (x : Desk P α) (v : FinPlace K) (f : α → 𝓞 K) (r : ℝ) :=
  r ≤ 0 ∨ ∃ b : Band, b.b ≤ b.a * (v.1.val:ℝ) ∧ x.Tag b f ∧ r ≤ b.ell

lemma economize [Probing P] [Flow.Laws P.flow] {x : Desk P α}
    (hz : ∀ i, ‖v.2 (f i) - (z i).val‖ < 1)
    {r r' : ℝ} (save : Saving x v f r) (lt : r' < r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Cap x.ctx (some v) 0 0 (.exact d z)
      ((Real.log v.1.val - r') * d) := by
  have s := Probing.single x v
  have := x.finite
  rcases save with r0 | ⟨b,bp,tag,le⟩
  · filter_upwards [self_mem_nhdsWithin] with d (pos : 0 < d)
    have c := digit_full (k := 1) s pos.le fun i => (z i).val
    rw [pow_one] at c
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_one,one_mul] at c
    exact c.enlarge (mul_le_mul_of_nonneg_right (show Real.log v.1.val ≤ _ - r' from by linarith) pos.le)
  obtain ⟨j,hj,ej⟩ := shrink b _ (lt.trans_le le)
  have jp := hj.2.trans_le (bp.trans (mul_le_mul_of_nonneg_right hj.1.le (by positivity)))
  let F : Frame S := Classical.ofNonempty
  filter_upwards [self_mem_nhdsWithin, hit_tag hz (tag v F j hj)] with d (pos : 0 < d) h
  have c := digit_save (F := F) (k := 1) s pos.le jp (f := fun i => (z i).val) (by simpa only [Int.cast_natCast] using h)
  rw [pow_one] at c
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_one,one_mul] at c
  exact c.enlarge (mul_le_mul_of_nonneg_right (by gcongr) pos.le)

lemma viaFiber [Finite β] [Flow.Laws P.flow] {x : Desk P α} {d r : ℝ} (hd : 0 < d)
    (z : α → β) (bal : ∀ a b, Nat.card {i // z i = a} = Nat.card {i // z i = b})
    (cap : Cap x.ctx (some v) 0 0 (.exact d z) (r * d)) :
    x.e ≤ Real.log (Nat.card α) - Real.log (Nat.card β) + r := by
  have := x.finite
  obtain ⟨i⟩ := x.nonempty
  have : Nonempty α := ⟨i⟩
  have : Nonempty β := ⟨z i⟩
  let G := {j // z j = z i}
  have : Nonempty G := ⟨⟨i,rfl⟩⟩
  let e : α ≃ β × G := (Equiv.sigmaFiberEquiv z).symm.trans <|
    (Equiv.sigmaCongrRight fun a => (Finite.card_eq.mp (bal a (z i))).some).trans
      (Equiv.sigmaEquivProd β G)
  let y := Prod.snd ∘ e
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne'), add_sub_cancel_left]
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,mul_comm d r, ← Q_injective x (some v) hd.le e.injective]
  have bill := cap (.exact d y)
  rw [zero_add] at bill
  refine (x.ctx.Q_mono _ _ ?_).trans (bill.trans (add_le_add_left ?_ _))
  · rw [Test.exact_le]
    intro j k h
    exact Prod.ext (show z j = z k from h le_rfl (by simp)) (show y j = y k from h le_rfl (by simp))
  · refine (Flow.Laws.aligned _ _ _ hd.le _).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    refine (Flow.Laws.size _ _).trans ?_
    apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective

variable [Probing P] [Flow.Laws P.flow] {I : Type} [Fintype I] {f : I → α → 𝓞 K}

lemma bound (x : Desk P α) {r : I → ℝ} (spread : Spread v f)
    (save : ∀ i, Saving x v (f i) (r i)) :
    x.e ≤ Real.log (Nat.card α) - ∑ i, r i := by
  obtain ⟨z,hz,bal⟩ := spread
  have tend : Tendsto (fun ε : ℝ => ∑ i, (r i - ε)) (𝓝[>] 0) (𝓝 (∑ i, r i)) := by
    apply tendsto_finsetSum
    intro i _
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
      from tendsto_id'.mpr nhdsWithin_le_nhds).const_sub (r i))
  apply ge_of_tendsto (tend.const_sub _)
  filter_upwards [self_mem_nhdsWithin] with ε (pos : 0 < ε)
  obtain ⟨d,hd,c⟩ := ((eventually_mem_nhdsWithin).and (eventually_all.mpr fun i =>
    economize (hz i) (save i) (sub_lt_self _ pos))).exists
  refine (viaFiber (v := v) (r := ∑ i, (Real.log v.1.val - (r i - ε))) hd z bal ?_).trans ?_
  · rw [Finset.sum_mul]
    exact Cap.of_sep _ _ c fun _ _ h => funext h
  · have : NeZero v.1.val := ⟨v.1.property.ne_zero⟩
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := I), Nat.card_eq_fintype_card
      (α := ZMod _), ZMod.card, Nat.cast_pow, Real.log_pow, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith

lemma ceiling (x : Desk P α) (v : FinPlace K) (b : I → Band) (f : I → α → 𝓞 K)
    (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f)
    (htag : ∀ i, x.Tag (b i) (f i)) :
    x.e ≤ Real.log (Nat.card α) - ∑ i, (b i).ell :=
  bound x hs fun i => .inr ⟨_,hb i,htag i,le_rfl⟩

end SpreadCap

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
