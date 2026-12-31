module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorRaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PolygonRaw
import OAI.NumberTheory.Langlands.Tensor.BasicOps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Retiling

We can move a single-copy label gate to a permutation of all
register slots, or a single-copy seam to replicated seams.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Sheet.Wiring

variable {X Y A B C ι : Type}

lemma shift_zip (x : Sheet X A) (y : Sheet X B) (r s : ℝ) (f : A → B → C) :
    (x.shift r).zipWith (y.shift s) f = (x.zipWith y f).shift (r+s) := by
  rw [zipWith_shift_right,zipWith_shift_left,shift_shift]

lemma fin_prod_mk [CommMonoid A] {n : ℕ} {I : Fin n → Type} [∀ i, Countable (I i)]
    (s : ∀ i, SFormat X (I i)) (v : ∀ i, I i → A) :
    ∏ i, mk (s i) (v i) = mk (.pi s) (fun j => ∏ i, v i (j i)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_def, singleton]
    refine reindex ⟨fun _ i => i.elim0, fun _ => (), fun _ => rfl,
      fun _ => funext (fun i => i.elim0)⟩ ?_ ?_ (fun _ => rfl)
    · intro x i j
      exact ⟨fun _ => trivial, fun _ k => k.elim0⟩
    · intro i
      simp [finsum_eq_sum_of_fintype]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i => s i.succ) (fun i => v i.succ), mk_mul]
    symm
    refine reindex (Fin.consEquiv I).symm ?_ ?_ ?_
    · intro x i j
      exact (@Fin.forall_fin_succ _ (fun k => (s k).fmt.eqAt x (i k) (j k))).symm
    · intro i
      simp only [SFormat.pi_score, SFormat.prod_score, finsum_eq_sum_of_fintype]
      exact (Fin.sum_univ_succ (fun k => (s k).score (i k))).symm
    · intro i
      exact (Fin.prod_univ_succ (fun k => v k (i k))).symm

lemma prod_mk [CommMonoid A] [Fintype ι] {I : ι → Type} [∀ i, Countable (I i)]
    (s : ∀ i, SFormat X (I i)) (v : ∀ i, I i → A) :
    ∏ i, mk (s i) (v i) = mk (.pi s) (fun j => ∏ i, v i (j i)) := by
  let e := (Fintype.equivFin ι).symm
  rw [← e.prod_comp, fin_prod_mk (fun i => s (e i)) (fun i => v (e i))]
  symm
  refine reindex (e.piCongrLeft I).symm ?_ ?_ ?_
  · intro x i j
    let P k := (s k).fmt.eqAt x (i k) (j k)
    exact show (∀ k, P (e k)) ↔ ∀ k, P k from e.surjective.forall.symm
  · intro i
    simp only [SFormat.pi_score, finsum_eq_sum_of_fintype]
    exact e.sum_comp (fun k => (s k).score (i k))
  · intro i
    exact e.prod_comp (fun k => v k (i k))

/-- Read a product of values after mapping. -/
lemma map_product [CommMonoid A] [CommMonoid B] [Fintype ι]
    (x : ι → Sheet X C) (r : ι → C → A) (g : ι → C → B) (f : A → B)
    (h : ∀ c : ι → C, f (∏ i, r i (c i)) = ∏ i, g i (c i)) :
    (∏ i, (x i).map (r i)).map f = ∏ i, (x i).map (g i) := by
  rw [← show (fun i => mk (x i).shape (x i).val) = x from funext fun _ => mk_out _]
  simp only [map_mk, prod_mk]
  congr 1
  funext i
  exact h (fun j => (x j).val (i j))

end OAI.NumberTheory.Langlands.Tensor.Sheet.Wiring


namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor Filter

variable {K : Type} [Field K] {L M : Lab finiteKit}

open Sheet.Wiring

lemma support_tile {x : Sheet Space (L → K)} {s} (hx : x.support ⊆ s) (n : ℕ) :
    (tile L n x).support ⊆ s :=
  Sheet.support_prod _ _ (fun _ _ => (Sheet.support_map ..).trans_subset hx)

lemma tile_mul (x y : Sheet Space (L → K)) (n : ℕ) :
    tile L n (x*y) = tile L n x * tile L n y := by
  rw [tile, tile, tile, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun _ _ => Sheet.map_mul_of _ _ _ (fun _ _ _ _ => rfl))

lemma tile_place (x : Sheet Space (L → K)) (n : ℕ) (u : Space → Space) :
    (tile L n x).place u = tile L n (x.place u) := by
  rw [tile, tile, Sheet.place_prod]
  exact Finset.prod_congr rfl (fun _ _ => Sheet.place_map ..)

lemma sum_tile [Fintype L] (x : Sheet Space (L → K)) (n : ℕ) :
    (tile L n x).map (fun v => ∑ i, v i) =
      ∏ _j : Fin (reps n), x.map (fun v => ∑ i, v i) := by
  apply map_product (fun _ => x)
  intro c
  rw [Fintype.prod_sum]
  simp only [Finset.prod_apply]
  exact (slotCode L n).symm.sum_comp (fun x => ∏ i, c i (x i))

lemma connect_tile [Fintype L] (x y : Sheet Space (L → K)) (n : ℕ) (D : ℝ) :
    connect D (tile L n x) (tile L n y) =
      ∏ _j : Fin (reps n), connect D x y := by
  rw [connector_eq, tile_place, ← tile_mul, sum_tile, connector_eq]

lemma log_slot (L : Lab finiteKit) (n : ℕ) :
    logCard ((register (replica L)).Raw n) = reps n * logCard L := by
  rw [logCard, ← Nat.card_congr (slotCode L n)]
  exact logCard_rp L n

private lemma normalize (i : Index) (b : EReal) (x y J r : ℝ) :
    ((i.N : EReal) * b + ↑(-(i.N*x) + -(i.N*y))) / i.s - ↑(J * (i.N*r)) =
      (i.s : EReal) * (b - ↑(x+y+i.s*J*r)) := by
  rw [← EReal.coe_natCast, i.cast_N]
  have h : 0 < (i.s : EReal) := EReal.coe_pos.mpr i.s_pos
  have h' : 0 < (↑(i.s ^ 2) : EReal) := EReal.coe_pos.mpr (pow_pos i.s_pos _)
  induction b
  case bot => rw [EReal.mul_bot_of_pos h', EReal.bot_add, EReal.bot_div_of_pos_ne_top h (by simp),
    EReal.bot_sub, EReal.bot_sub, EReal.mul_bot_of_pos h]
  case top => rw [EReal.mul_top_of_pos h', EReal.top_add_coe, EReal.top_div_of_pos_ne_top h (by simp),
    EReal.top_sub_coe, EReal.top_sub_coe, EReal.mul_top_of_pos h]
  rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_sub,
    ← EReal.coe_sub, ← EReal.coe_mul]
  congr 1
  have hs := i.s_pos
  field_simp
  ring

variable {T : Thermal K}

theorem price_tile [SheetAPI] (x y : Panel T L) (J : ℝ) (i : Index) (w : T.Sample i) :
    T.price x.raw y.raw J i w = (i.s : EReal) * x.net y J i w := by
  let := Fintype.ofFinite (L : Type)
  simp only [Thermal.price, Panel.raw, Thermal.Raw.pair]
  rw [log_slot, connector_shift, (T.law i w).toLaw.sheet.shift, connect_tile,
    (T.law i w).toLaw.sheet.finset_prod, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, EReal.nsmul_eq_mul]
  change ((i.N : EReal) * _ + _) / _ - ↑(J * (i.N * logCard L)) = _
  rw [normalize, connector_eq]
  simp only [Panel.net, Panel.bill, finsum_eq_sum_of_fintype]

lemma tile_label (n : ℕ) (z : Space) :
    tile L n (label (K := K) z id) = label z id := by
  unfold tile label
  simp only [Sheet.map_mk]
  rw [fin_prod_mk]
  refine Sheet.reindex (slotCode L n) ?_ ?_ ?_
  · intro x i j
    simp
    exact ⟨fun h k e => congrFun (h e) k, fun h e => funext fun k => h k e⟩
  · intro i
    simp [finsum_eq_sum_of_fintype]
  · intro i
    ext y
    simp only [Finset.prod_apply, id_eq]
    split
    · rename_i h
      rw [h, Equiv.symm_apply_apply]
      simp
    · rename_i h
      have hn : (slotCode L n).symm y ≠ i := by rwa [Ne, Equiv.symm_apply_eq]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

lemma tile_labels (n : ℕ) (s : Finset Space) :
    tile L n (labels (K := K) s id) = labels s id := by
  classical
  unfold labels
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, tile]
    exact Finset.prod_eq_one fun i _ => by rw [Sheet.one_def, Sheet.map_singleton]; rfl
  | @insert z s h ih => rw [Finset.prod_insert h, Finset.prod_insert h, tile_mul, ih, tile_label]

theorem Thermal.body_raw (T : Thermal K) (L : Lab finiteKit) (B : Body) :
    (T.body L B).raw = T.polygon (register (replica L)) B := by
  unfold polygon Panel.raw body
  congr 1
  funext i t
  dsimp only
  rw [tile_labels, log_slot]
  simp only [Index.N]
  congr 1
  ring

private abbrev Slots (L : Lab finiteKit) (n : ℕ) := (register (replica L)).Raw n

private def pre {I J : Type} (f : I → J) (v : J → K) : I → K := fun i => v (f i)

set_option backward.isDefEq.respectTransparency.types false in
private lemma tile_pre (x : Sheet Space (L → K)) (n : ℕ) (f : M → L)
    (F : Slots M n → Slots L n)
    (hf : ∀ y i, (slotCode L n).symm (F y) i = f ((slotCode M n).symm y i)) :
    tile M n (x.map (pre f)) = (tile L n x).map (pre F) := by
  symm
  simp only [tile,Sheet.map_map]
  apply map_product
  intro c
  funext y
  simp [pre, hf]

section Act

open Matrix

lemma wireOver_eq {A B : Wires} (e : Mor A B) (g : ∀ n, A.Raw n → B.Raw n)
    (hg : e.Tracks g) :
    ∀ᶠ n in u.f, e.wireOver K n = wire K (g n) := by
  classical
  filter_upwards [hg.writes.wireMat_eq] with n hn
  rw [Mor.wireOver, hn]
  ext
  simp [wire_apply, apply_ite]

private lemma mulVec_wire_tiles {I J : Type} [Fintype I] (f : I ≃ J) :
    (wire K f).mulVec = fun v j => v (f.symm j) := by
  classical
  funext v j
  simp [mulVec, dotProduct, wire_apply, ← Equiv.symm_apply_eq]

lemma act_tracks {A B : Row Wires} (x : T.Raw A)
    (e : A.Iso B) (g : ∀ n, A.Raw n ≃ B.Raw n)
    (h : e.hom.Tracks (fun n => g n)) :
    ∀ᶠ i in omega.f, ∀ t, (x.act e).dn i t =
      (x.dn i t).map (fun v j => v ((g i.n).symm j)) ∧
      (x.act e).up i t = (x.up i t).map (fun v j => v ((g i.n).symm j)) := by
  have hi : e.inv.Tracks (fun n => (g n).symm) := by
    have he : e.toIsoA = ofEquiv _ _ g := IsoA.ext (h.eq_refl (tracksEquiv ..))
    rw [he]
    exact tracksEquiv_inv ..
  filter_upwards [tendsto_n.eventually (wireOver_eq (K := K) _ _ h),
    tendsto_n.eventually (wireOver_eq (K := K) _ _ hi)] with i he hd t
  simp only [Thermal.Raw.act, he, hd, wire_symm, transpose_transpose, mulVec_wire_tiles]
  exact ⟨rfl,rfl⟩

end Act

set_option backward.isDefEq.respectTransparency.types false in
theorem gate_tile (x : Panel T L) (e : L.Gate M) :
    let a := x.raw.act (gate (replica.gate e))
    let b := (x.gate e).raw
    ∀ᶠ i in omega.f, ∀ t, a.dn i t = b.dn i t ∧ a.up i t = b.up i t := by
  let g (n) := (slotCode L n).symm.trans
    (((rp n).gate e).toEquiv.trans (slotCode M n))
  have h := act_tracks x.raw (gate (replica.gate e)) g (gate_tracks _ (replica_gate e))
  dsimp only
  filter_upwards [h] with i hi t
  rw [(hi t).1, (hi t).2]
  simp only [Panel.raw, Panel.gate, Thermal.Raw.pair, and_self, Sheet.map_shift]
  congr 1
  refine (tile_pre (x.draw _ _) _ e.symm (g i.n).symm ?_).symm
  intro y j
  simp only [g, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem product_tile (x : Panel T L) (y : Panel T M) :
    let a := (x.raw.mul y.raw).act ((joinIso _ _).trans (gate (replica.mul L M)))
    let b := (x.prod y).raw
    ∀ᶠ i in omega.f, ∀ t, a.dn i t = b.dn i t ∧ a.up i t = b.up i t := by
  let g (n) : Slots L n × Slots M n ≃ Slots (L.prod M) n :=
    (Equiv.prodCongr (slotCode L n).symm (slotCode M n).symm).trans
      (((rp n).mul L M).toEquiv.trans (slotCode _ n))
  have ht := (joinIso_tracks (replica L) (replica M)).seq
    (gate_tracks _ (replica_mul L M))
  have h := act_tracks (x.raw.mul y.raw) ((joinIso _ _).trans (gate (replica.mul L M))) g
    (ht.congr (Eventually.of_forall fun n => by
      ext a
      dsimp only [Function.comp_apply]
      rw [Equiv.symm_apply_apply]
      rfl))
  dsimp only
  filter_upwards [h] with i hi t
  rw [(hi t).1, (hi t).2]
  simp only [Thermal.Raw.mul, Panel.raw, Panel.prod, Thermal.Raw.pair, and_self,
    shift_zip, Sheet.map_shift, mul_add, neg_add]
  congr 1
  have l := tile_pre (x.draw i.b t) i.n (M := L.prod M) Prod.fst
    (fun z => ((g i.n).symm z).1) (by
      intro z j
      simp [g]
      rfl)
  have r := tile_pre (y.draw i.b t) i.n (M := L.prod M) Prod.snd
    (fun z => ((g i.n).symm z).2) (by
      intro z j
      simp [g]
      rfl)
  unfold pre at l r
  rw [tile_mul, l, r, Sheet.mul_def, Sheet.zipWith_map_left, Sheet.zipWith_map_right,
    Sheet.map_zipWith]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
