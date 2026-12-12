module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthPowers
import Mathlib.FieldTheory.Finiteness
import Mathlib.Topology.Algebra.Group.Units

/-!
# Layer sizes

For a subgroup of GL over ℤ_p, identifies the layer index with the
cardinality of a subspace. Shows these are increasing (at depth
≥2, or ≥1 for p odd), eventually p to the slope dimension. Thus
observing the predicted index at a given depth gives a certificate
of fullness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open scoped Matrix.Norms.Elementwise MatrixUltra
open Matrix Topology Filter

variable (p : Nat.Primes) {n : Type} [Fintype n] [DecidableEq n]

variable {H K : Subgroup (GL n ℤ_[p])} {a b : ℕ}

namespace Depth

def layer (H : Subgroup (GL n ℤ_[p])) (a : ℕ) :
    Submodule (F p) (Matrix n n (F p)) :=
  Submodule.span _ {X | ∃ x ∈ H, ∃ A, HasSlope p a x A ∧ red p A = X}

variable {X : Matrix n n (F p)}

theorem mem_layer (ha : 1 ≤ a) :
    X ∈ layer p H a ↔ ∃ x ∈ H, ∃ A, HasSlope p a x A ∧ red p A = X := by
  let S : AddSubmonoid (Matrix n n (F p)) := {
    carrier := {X | ∃ x ∈ H, ∃ A, HasSlope p a x A ∧ red p A = X}
    zero_mem' := ⟨1,H.one_mem,0,HasSlope.one,map_zero _⟩
    add_mem' := by
      rintro _ _ ⟨x,hx,A,hA,rfl⟩ ⟨y,hy,B,hB,rfl⟩
      exact ⟨_,H.mul_mem hx hy, _, hA.mul hB, by
        rw [map_add, map_mul, hB.red_one ha, mul_one]⟩
  }
  refine ⟨?_, fun h => Submodule.subset_span h⟩
  change _ → X ∈ S
  intro h
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact S.zero_mem
  | add _ _ _ _ x y => exact S.add_mem x y
  | smul c _ _ x =>
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem x _

theorem layer_step (H : Subgroup (GL n ℤ_[p])) (ha : Deep p a) :
    layer p H a ≤ layer p H (a+1) := by
  intro X hX
  obtain ⟨x,hx,A,hA,rfl⟩ := (mem_layer p ha.pos).mp hX
  obtain ⟨B,hB,e⟩ := hA.step ha.pos
  exact Submodule.subset_span ⟨_, H.pow_mem hx _, _, hB, e ha⟩

theorem layer_le (H : Subgroup (GL n ℤ_[p])) (ha : Deep p a) :
    layer p H a ≤ reduction p (space p H) := by
  intro X hX
  obtain ⟨x,hx,A,hA,rfl⟩ := (mem_layer p ha.pos).mp hX
  obtain ⟨B,e,ht⟩ := lift_limit p hA ha
  exact ⟨B,limit_mem p hx ht,e⟩

theorem eventually_mem_layer (hX : X ∈ reduction p (space p H)) :
    ∀ᶠ a in atTop, X ∈ layer p H a := by
  obtain ⟨A,hA,rfl⟩ := hX
  obtain ⟨x,hx,ht⟩ := (mem_space p).mp hA
  filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with a ha
  rw [dist_eq_norm] at ha
  obtain ⟨B,hB⟩ := valMat_surj p (X := slope p a (x a)) (by
    rw [← sub_add_cancel (slope p a (x a)) (valMat p A)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha.le (norm_valMat ..)))
  rw [← hB, ← red_eq_iff] at ha
  exact Submodule.subset_span ⟨_,hx a,B,hB,ha⟩

theorem eventually_layer (H : Subgroup (GL n ℤ_[p])) :
    ∀ᶠ a in atTop, layer p H a = reduction p (space p H) := by
  filter_upwards [eventually_ge_atTop 2, eventually_all.mpr
    (fun X : reduction p (space p H) => eventually_mem_layer p X.prop)] with a ha h
  exact le_antisymm (layer_le p H (deep p ha)) (fun X hX => h ⟨_,hX⟩)

theorem layerIndex_card (H : Subgroup (GL n ℤ_[p])) (ha : 1 ≤ a) :
    layerIndex p H a = Nat.card (layer p H a) := by
  choose x hx A hA e using (fun X : layer p H a => (mem_layer p ha).mp X.prop)
  let f (X : layer p H a) :
      (H ⊓ depth p n a).map (redPow p (a+1)) :=
    ⟨redPow p (a+1) (x X), x X, ⟨hx X,(hA X).mem⟩, rfl⟩
  rw [layerIndex_eq]
  symm
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro X Y h
    apply Subtype.ext
    rw [← e X, ← e Y, (hA X).red_iff (hA Y)]
    exact congrArg Subtype.val h
  rintro ⟨_, y, ⟨hy,h⟩,rfl⟩
  obtain ⟨B,hB⟩ := (depth_iff_exists p).mp h
  let X : layer p H a :=
    ⟨red p B, (mem_layer p ha).mpr ⟨y,hy,B,hB,rfl⟩⟩
  exact ⟨X, Subtype.ext (((hA X).red_iff hB).mp (e X))⟩

end Depth

open Depth

theorem layerIndex_pow (H : Subgroup (GL n ℤ_[p])) (ha : 1 ≤ a) :
    layerIndex p H a = p.val ^ Module.finrank (F p) (layer p H a) := by
  rw [layerIndex_card p H ha, Module.natCard_eq_pow_finrank (K := F p),
    show Nat.card (F p) = _ from Nat.card_zmod _]

theorem layerIndex_le (H : Subgroup (GL n ℤ_[p])) (ha : Deep p a) :
    layerIndex p H a ≤ p.val ^ slopeDim p H := by
  rw [layerIndex_pow p H ha.pos, slopeDim, ← finrank_reduction]
  exact Nat.pow_le_pow_right p.prop.pos (Submodule.finrank_mono (layer_le p H ha))

theorem layerIndex_mono_depth (H : Subgroup (GL n ℤ_[p])) (ha : Deep p a)
    (hab : a ≤ b) : layerIndex p H a ≤ layerIndex p H b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    refine le_trans ih ?_
    have hb := ha.mono hab
    rw [layerIndex_pow p H hb.pos, layerIndex_pow p H (by omega)]
    exact Nat.pow_le_pow_right p.prop.pos (Submodule.finrank_mono (layer_step p H hb))

theorem layerIndex_eventually (H : Subgroup (GL n ℤ_[p])) :
    ∀ᶠ a in atTop, layerIndex p H a = p.val ^ slopeDim p H := by
  filter_upwards [eventually_ge_atTop 1, eventually_layer p H] with a ha e
  rw [layerIndex_pow p H ha, e, finrank_reduction, slopeDim]

/-- Fullness certificate. -/
theorem depth_full (ha : Deep p a) (hc : IsClosed (H : Set (GL n ℤ_[p])))
    (h : H ≤ K) (hidx : p.val ^ slopeDim p K ≤ layerIndex p H a) :
    K ⊓ depth p n a ≤ H := by
  intro x hx
  let : IsTopologicalGroup (GL n ℤ_[p]) := inferInstanceAs (IsTopologicalGroup (Matrix n n ℤ_[p])ˣ)
  have hb := (depth_basis p n).comap (fun y => y * x⁻¹)
  rw [nhds_translation_mul_inv] at hb
  refine hc.closure_subset ((mem_closure_iff_nhds_basis hb).mpr ?_)
  rintro b -
  change ∃ y ∈ H, y * x⁻¹ ∈ depth p n b
  have h0 : ∃ y ∈ H, y * x⁻¹ ∈ depth p n a :=
    ⟨1,H.one_mem, by rw [one_mul]; exact (depth p n a).inv_mem hx.2⟩
  rcases le_total b a with hba | hab
  · obtain ⟨y,hy,hya⟩ := h0
    exact ⟨y,hy,depth_anti p n hba hya⟩
  induction b, hab using Nat.le_induction with
  | base => exact h0
  | succ b hab ih =>
    have hi : layerIndex p K b ≤ layerIndex p H b :=
      (layerIndex_le p K (ha.mono hab)).trans
        (hidx.trans (layerIndex_mono_depth p H ha hab))
    rw [layerIndex_eq, layerIndex_eq] at hi
    have e := Subgroup.eq_of_le_of_card_ge
      (Subgroup.map_mono (inf_le_inf_right _ h)) hi
    obtain ⟨y,hy,hyb⟩ := ih
    obtain ⟨z,⟨hz,_⟩,ez⟩ := e.ge
      ⟨y * x⁻¹, ⟨K.mul_mem (h hy) (K.inv_mem hx.1),hyb⟩, rfl⟩
    refine ⟨z⁻¹ * y,H.mul_mem (H.inv_mem hz) hy,?_⟩
    rw [mul_assoc, mem_depth, map_mul, map_inv, ez, inv_mul_cancel]

end OAI.NumberTheory.Transcendence.MumfordTate.J
