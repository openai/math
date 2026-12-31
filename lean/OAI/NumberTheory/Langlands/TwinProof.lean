module

public import OAI.NumberTheory.Langlands.Tile.Twin
import OAI.NumberTheory.Langlands.ErasePairing
import OAI.NumberTheory.Langlands.Equip.HidePre

/-!
# Low-high tile expansion on two registers

We can repeat the tile expansion argument: on the low side tensor
the reading with top (so tensor the negative point with zero);
on the high side take both reading and body through preimage by
the additive map. The expansion term now involves a scalar.
-/

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

namespace Book.Sparse

variable {W V K : Type} [AddCommGroup W] [AddCommGroup V] [AddCommGroup K]
  [Finite W] [Finite V] [Finite K]

omit [AddCommGroup W] [Finite W] [Finite V] [Finite K] in
private theorem productCoset {r : Reading W} {g : W ≃ K} {H : AddSubgroup K}
    (hr : r.comap g.symm = Reading.coset H) :
    (r.prod (⊤ : Reading V)).comap (g.prodCongr (.refl V)).symm =
      Reading.coset (H.prod ⊥) := by
  ext p q
  rw [Reading.part_comap, Partn.same_comap, Reading.part_prod, Partn.same_prod,
    Reading.coset_same]
  change (r.comap g.symm).part.same p.1 q.1 ∧ p.2 = q.2 ↔
    p.1 - q.1 ∈ H ∧ p.2 - q.2 = 0
  rw [hr, Reading.coset_same, sub_eq_zero]

omit [Finite W] in
private theorem loss_product (g : W ≃ K) :
    quasiLoss (g.prodCongr (.refl V)) = quasiLoss g := by
  change quasiLoss (Prod.map g (AddMonoidHom.id V)) = _
  rw [quasiLoss_prod, quasiLoss_additive (AddMonoidHom.id V), add_zero]

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]

private theorem register {b : Book (W × V) X} (h : b.Sparse) (hp : TwoChainPages)
    {r s : Reading W} {A B : Body W}
    {D : ℝ} (hd : digitLoss (W × V) ≤ D)
    (hr : r.hideCost A ≤ 17 * D) (hs : s.hideCost B ≤ 17 * D)
    (g : W ≃ K) (hg : quasiLoss g ≤ 2 * D)
    {H : AddSubgroup K} (hrH : r.comap g.symm = Reading.coset H)
    (e : W × V ≃ W × V) (f : W × V →+ W) (he : ∀ p, f p = (e p).1) :
    |pairing (b.left r.negPoint) ((b.relabel e).left s.point) +
      b.rate * (((A.prod 0).push f).drift B)| ≤
      relabelConst * b.rate * (D + Real.sqrt (D * r.hidden)) := by
  have hf : Equip f := ⟨V, e, he⟩
  have hr' : (r.prod (⊤ : Reading V)).hideCost (A.prod 0) ≤ 17 * D := by
    rw [Reading.hideCost_prod, ← Reading.coset_bot, ← Body.subgroup_bot,
      Reading.hideCost_coset_self, add_zero]
    exact hr
  have hs' : (hf.pre s).hideCost (B.comap f) ≤ 17 * D := by
    rwa [Equip.hideCost_pre]
  have heq : hf.pre s = (s.prod ⊥).comap e := by
    ext p q
    rw [Equip.pre_same, Reading.part_comap, Partn.same_comap, Reading.part_prod, Partn.same_prod,
      he, he]
    exact (and_iff_left trivial).symm
  have hi := h.pairing_relabel hp _ _ (productCoset hrH) hd
    (by rwa [loss_product]) hr' hs'
  rw [heq, Reading.point_comap, Reading.point_prod, Reading.point_bot, Reading.negPoint_prod,
    Reading.negPoint_top, Body.drift_comap_right _ _ hf.surjective,
    Reading.hidden_prod, Reading.hidden_top, add_zero] at hi
  exact hi

end Book.Sparse

namespace Tile

section

variable {R P S ι κ V : Type} [CommRing R] [CommRing P] [CommRing S] [AddCommGroup V]
  (T : Tile R P S)

private theorem mem_col_smul (a : R) (c x : ι → R) :
    x ∈ T.col (a • c) ↔ ∃ y ∈ T.col c, a • y = x := by
  change x ∈ (T.col (a • c) : Set _) ↔ x ∈ (a • ·) '' (T.col c : Set _)
  rw [col, col, Body.coe_push, Body.coe_push, Set.image_image]
  have e : (fun t => a • colMap c t) = colMap (a • c) :=
    funext fun t => smul_comm a t c
  rw [e]

private theorem col_push
    (f : (κ → ι → R) × V →+ (κ → ι → R))
    (a : R) (ha : ∀ w, f (w,0) = a • w)
    (c : ι → R) :
    (((T.col c).copies κ).prod 0).push f = (T.col (a • c)).copies κ := by
  apply SetLike.coe_injective
  rw [Body.coe_push]
  ext x
  constructor
  · rintro ⟨⟨w,v⟩, ⟨hw,hv⟩, rfl⟩
    have : v = 0 := Body.mem_zero.mp hv
    subst v
    rw [ha]
    exact fun i => (mem_col_smul ..).mpr ⟨_, hw i, rfl⟩
  · intro h
    choose w hw he using fun i => (mem_col_smul ..).mp (h i)
    exact ⟨(w,0), ⟨hw, Body.zero_mem _⟩, (ha w).trans (funext he)⟩

end

universe u

public theorem twin_of_twoChain (hp : TwoChainPages) : ∃ C, 0 < C ∧ Twin.{u} C := by
  refine ⟨relabelConst, relabelConst_pos, ?_⟩
  intro R P S P' S' ι κ V _ _ _ _ _ _ _ _ _ _ _ _ _ _ X _ _ _
    B low high e a c r h hadd ha hc hr k d
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have h₁ := mul_nonneg hk low.loss_nonneg
  have h₂ := mul_nonneg hk high.loss_nonneg
  have hd0 := zero_le_one.trans (one_le_digitLoss ((κ → ι → R) × V))
  have hd : digitLoss ((κ → ι → R) × V) ≤ d := by
    unfold d
    linear_combination h₁ + h₂
  have hl : k * low.loss ≤ d := by
    unfold d
    linear_combination h₂ + hd0
  have hEr : (low.erase κ c).hideCost ((low.col c).copies κ) ≤ 17 * d := by
    apply (low.erase_hideCost κ hc).trans
    change k * _ ≤ _
    linear_combination 17 * hl
  have hPe : (high.peek κ r).hideCost ((high.row r).copies κ) ≤ 17 * d := by
    apply (high.peek_hideCost κ hr).trans
    change k * _ ≤ _
    unfold d
    linear_combination 17 * hd0 + 17 * h₁ + 12 * h₂
  have hg : quasiLoss (low.expose κ hc).equiv ≤ 2 * d :=
    (low.expose κ hc).quasiLoss_equiv.trans
      (mul_le_mul_of_nonneg_left ((low.quasiLoss_plug hc).trans hl) (by norm_num))
  let f : (κ → ι → R) × V →+ (κ → ι → R) :=
    AddMonoidHom.mk' (fun p => (e p).1) hadd
  rw [low.erase_eq κ hc] at hEr
  have hi := h.register hp hd hEr hPe _ hg (low.expose κ hc).erase_relabel e f (fun _ => rfl)
  rw [col_push low f a ha, Body.drift_copies, drift_col_row _ _ _ hr,
    dotProduct_smul, smul_eq_mul, ← mul_assoc, ← low.erase_eq κ hc,
    low.erase_hidden κ hc] at hi
  exact hi

end Tile
end OAI.NumberTheory.Langlands
