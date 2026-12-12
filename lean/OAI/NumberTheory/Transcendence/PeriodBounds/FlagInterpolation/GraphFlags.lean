module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# ThermalShift: tape step of the graph trick

For later use in strictness. Take an arrow f from X to Y.
If each slot has a filtered left inverse B of the appropriate cost,
we produce an auxiliary collection of tapes Z on I + J.

* A shear by f maps (high, Y) into Z.
* Meeting Z with (high, low) gives (X, low), with Joint bases.

Also the dual.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix

variable {Ω I J I' J' : Type*} {N : ℕ} {u : Ultrafilter Ω}
  {K : LogScale u} {ξ : Splits} {r : Fin 3}

/-! ### Extremes -/

section Peaks

variable {R : Type*} [Field R] {F : Tape R I} {G : Tape R J}

abbrev flatTape (n : ℤ) : Tape R I := std (fun _ => n)
abbrev roof (N : ℕ) : Tape R I := flatTape (N:ℤ)
abbrev rootTape (N : ℕ) : Tape R I := flatTape (-(N:ℤ))

lemma flat_top {n p : ℤ} (hp : p ≤ n) : flatTape n p = (⊤ : Submodule R (I → R)) :=
  std_top.mpr fun _ => hp

lemma flat_bot {n p : ℤ} (hp : n < p) : flatTape n p = (⊥ : Submodule R (I → R)) :=
  std_bot.mpr fun _ => hp

lemma fits_roof : Fits N (roof N : Tape R I) :=
  fits_std.mpr fun _ => ⟨by omega, le_rfl⟩

lemma fits_root : Fits N (rootTape N : Tape R I) :=
  fits_std.mpr fun _ => ⟨le_rfl, by omega⟩

lemma Fits.le_roof (h : Fits N F) : F ≤ roof N := by
  intro p
  rcases le_or_gt p (N:ℤ) with hp|hp
  · rw [roof, flat_top hp]; exact le_top
  · rw [h.bot hp]; exact bot_le

lemma Fits.root_le (h : Fits N F) : rootTape N ≤ F := by
  intro p
  rcases le_or_gt p (-(N:ℤ)) with hp|hp
  · rw [h.top hp]; exact le_top
  · rw [rootTape, flat_bot hp]; exact bot_le

variable [Fintype I] {M : Matrix J I R}

lemma maps_flat {n : ℤ} : Maps (flatTape n) (flatTape n) M :=
  maps_std.mpr (fun _ _ h => False.elim (by simp at h))

lemma Fits.maps_roof (h : Fits N F) : Maps F (roof N) M :=
  maps_flat.mono h.le_roof le_rfl

lemma Fits.maps_root (h : Fits N G) : Maps (rootTape N) G M :=
  maps_flat.mono le_rfl h.root_le

lemma shows_flat [DecidableEq I] {n : ℤ} {A : Matrix I I R} (ha : IsUnit A) :
    Shows (flatTape n) (fun _ => n) A :=
  (Shows.mk_iff ha).mpr ⟨maps_flat,maps_flat⟩

end Peaks

section Pair

variable {R : Type*} [Field R] (F F' : Tape R I) (G G' : Tape R J)

lemma inf_pair : pairTape F G ⊓ pairTape F' G' = pairTape (F ⊓ F') (G ⊓ G') := by
  funext p
  simp only [Pi.inf_apply, pairTape, pairSpace, ← Submodule.prod_inf_prod, Submodule.comap_inf]

lemma sup_pair : pairTape F G ⊔ pairTape F' G' = pairTape (F ⊔ F') (G ⊔ G') := by
  funext p
  simp only [Pi.sup_apply, pairTape, pairSpace, ← Submodule.prod_sup_prod]
  exact (Submodule.comap_sup_of_injective (LinearEquiv.injective _) (by simp) (by simp)).symm

end Pair

def Pack.roof (X : Pack u I) (N : ℕ) : Pack u I :=
  Pack.one X.wt (FlagInterpolation.roof N)

def Pack.root (X : Pack u I) (N : ℕ) : Pack u I :=
  Pack.one X.wt (rootTape N)

lemma Pack.roof_valid (X : Pack u I) (N : ℕ) : (X.roof N).Valid N := fun _ => fits_roof

lemma Pack.root_valid (X : Pack u I) (N : ℕ) : (X.root N).Valid N := fun _ => fits_root

lemma Pack.Valid.pair {X : Pack u I} {Y : Pack u J}
    (hx : X.Valid N) (hy : Y.Valid N) : (X.pair Y).Valid N :=
  fun r => (hx r).pair (hy r)

/-! ### Blocks -/

lemma Weighted.fromBlocks {R : Type*} [Zero R] {w : I → ℤ} {v : J → ℤ}
    {w' : I' → ℤ} {v' : J' → ℤ}
    {A : Matrix I' I R} {B : Matrix I' J R} {C : Matrix J' I R} {D : Matrix J' J R}
    (h₁ : Weighted w w' A) (h₂ : Weighted v w' B) (h₃ : Weighted w v' C)
    (h₄ : Weighted v v' D) :
    Weighted (Sum.elim w v) (Sum.elim w' v') (fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact fun h => h₁ h
  · exact fun h => h₂ h
  · exact fun h => h₃ h
  · exact fun h => h₄ h

lemma all_blocks {q : Regime} {R : Type*} [Norm R]
    {A : Matrix I' I (UltraGerm u R)} {B : Matrix I' J (UltraGerm u R)}
    {C : Matrix J' I (UltraGerm u R)} {D : Matrix J' J (UltraGerm u R)}
    (h₁ : K.All q A) (h₂ : K.All q B) (h₃ : K.All q C) (h₄ : K.All q D) :
    K.All q (fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact h₁ i j
  · exact h₂ i j
  · exact h₃ i j
  · exact h₄ i j

lemma Thin.fromBlocks [Finite I] [Finite J] [Finite I'] [Finite J']
    {A : Matrix I' I (UltraGerm u ℂ)} {B : Matrix I' J (UltraGerm u ℂ)}
    {C : Matrix J' I (UltraGerm u ℂ)} {D : Matrix J' J (UltraGerm u ℂ)}
    (h₁ : Thin K ξ r A) (h₂ : Thin K ξ r B) (h₃ : Thin K ξ r C) (h₄ : Thin K ξ r D) :
    Thin K ξ r (fromBlocks A B C D) := by
  rw [thin_iff]
  rintro (i|i) (j|j)
  · exact h₁.entry i j
  · exact h₂.entry i j
  · exact h₃.entry i j
  · exact h₄.entry i j

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {w : I → ℤ} {v : J → ℤ}

lemma Feasible.pair {A : Matrix I I (UltraGerm u ℂ)} {B : Matrix J J (UltraGerm u ℂ)}
    (ha : Feasible K ξ r w A) (hb : Feasible K ξ r v B) (ua : IsUnit A) (ub : IsUnit B) :
    Feasible K ξ r (Sum.elim w v) (fromBlocks A 0 0 B) := by
  rw [Feasible, tilt_sum,
    inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true (tilt_unit ..) (tilt_unit ..)),
    inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true ua ub)]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add]
  exact ⟨ha.1.fromBlocks .zero .zero hb.1, ha.2.fromBlocks .zero .zero hb.2⟩

lemma Feasible.change {P A : Matrix I I (UltraGerm u ℂ)} {w' : I → ℤ}
    (ha : Feasible K ξ r w A)
    (hp : Thin K ξ r (turn K w w' P)) (hi : Thin K ξ r (turn K w' w P⁻¹)) :
    Feasible K ξ r w' (P * A) := by
  constructor
  · simpa only [turn, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (tilt_det ..)] using hp.mul ha.1
  · rw [Matrix.mul_inv_rev]
    simpa only [turn, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ (tilt_det ..)] using ha.2.mul hi

variable {F F' : Tape (UltraGerm u ℂ) I} {G G' : Tape (UltraGerm u ℂ) J}

lemma Joint.pair (hf : Joint K ξ r w F F') (hg : Joint K ξ r v G G') :
    Joint K ξ r (Sum.elim w v) (pairTape F G) (pairTape F' G') := by
  obtain ⟨_,_,_,hf,hf',ha⟩ := hf
  obtain ⟨_,_,_,hg,hg',hb⟩ := hg
  exact ⟨_,_,_,hf.pair hg,hf'.pair hg',ha.pair hb hf.unit hg.unit⟩

lemma Joint.push (h : Joint K ξ r w F F') {P : Matrix I I (UltraGerm u ℂ)} {w' : I → ℤ}
    (hu : IsUnit P) (hp : Thin K ξ r (turn K w w' P)) (hi : Thin K ξ r (turn K w' w P⁻¹)) :
    Joint K ξ r w' (push P F) (push P F') := by
  obtain ⟨_,_,_,hf,hf',ha⟩ := h
  exact ⟨_,_,_,hf.push hu,hf'.push hu,ha.change hp hi⟩

lemma Fits.joint_flat (h : Fits N F) {n : ℤ} : Joint K ξ r w F (flatTape n) := by
  obtain ⟨_,_,_,s,-,t⟩ := h.joint_self (K := K) (ξ := ξ) (r := r) (w := w)
  exact ⟨_,_,_,s,shows_flat s.unit,t⟩

namespace ThermalShift

variable {B : Matrix I J (UltraGerm u ℂ)}

private abbrev up (B : Matrix I J (UltraGerm u ℂ)) : Matrix (I ⊕ J) (I ⊕ J) (UltraGerm u ℂ) :=
  fromBlocks 1 B 0 1

private lemma unitUp (B : Matrix I J (UltraGerm u ℂ)) : IsUnit (up B) :=
  isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,isUnit_one⟩

private lemma invUp (B : Matrix I J (UltraGerm u ℂ)) : (up B)⁻¹ = up (-B) := by
  unfold up
  rw [inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true isUnit_one isUnit_one)]
  simp

private lemma costUp (hb : Thin K ξ r (turn K v w B)) :
    Thin K ξ r (turn K (Sum.elim w v) (Sum.elim w v) (up B)) := by
  have he : turn K (Sum.elim w v) (Sum.elim w v) (up B) =
      fromBlocks (turn K w w 1) (turn K v w B) (turn K w v 0) (turn K v v 1) := by
    ext (_|_) (_|_) <;>
      simp only [up, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, turn_apply, Sum.elim_inl, Sum.elim_inr]
  rw [he, turn_one, turn_zero, turn_one]
  exact Thin.fromBlocks .one hb .zero .one

-- if B maps G→F, up fixes pair
private lemma fixUp (hb : Maps G F B) :
    push (up B) (pairTape F G) = pairTape F G :=
  (Maps.one.fromBlocks hb .zero .one).push_eq (unitUp _)

private lemma jointUp (hf : Fits N F) (hg : Fits N G)
    (hb : Thin K ξ r (turn K v w B)) :
    Joint K ξ r (Sum.elim w v) (push (up B) (pairTape F G))
      (pairTape (roof N) (rootTape N)) := by
  rw [← fixUp (fits_root.maps_roof (M := B) (N := N))]
  exact (hf.joint_flat.pair hg.joint_flat).push (unitUp _) (costUp hb)
    (by rw [invUp]; exact costUp (by rw [turn_neg]; exact hb.neg))

variable {M : Matrix J I (UltraGerm u ℂ)}

private lemma arrowInj (hb : Maps G F B) (hr : B * M = 1)
    (hg : Fits N G) :
    Maps (pairTape (roof N) G) (push (up B) (pairTape F (roof N))) (fromBlocks 1 0 M 1) := by
  have he : fromBlocks 1 0 M 1 = up B * fromBlocks 0 (-B) M 1 := by
    simp [up, fromBlocks_multiply, hr]
  have hn : Maps G F (-B) := by simpa using hb.smul (-1)
  rw [he]
  exact Maps.to_push.mul (Maps.zero.fromBlocks hn fits_roof.maps_roof hg.maps_roof)

private lemma arrowOnto (hb : Maps G F B) (hr : M * B = 1)
    (hf : Fits N F) :
    Maps (push (up B) (pairTape (rootTape N) G)) (pairTape F (rootTape N))
      (fromBlocks 1 0 (-M) 1) := by
  rw [← push_le, ← push_mul, push_le]
  rw [up, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.neg_mul, hr, add_zero,
    neg_add_cancel]
  exact Maps.fromBlocks hf.maps_root hb fits_root.maps_root .zero

private lemma infInj (B : Matrix I J (UltraGerm u ℂ)) (hf : Fits N F) :
    push (up B) (pairTape F (roof N)) ⊓ pairTape (roof N) (rootTape N) =
      pairTape F (rootTape N) := by
  rw [← fixUp (fits_root.maps_roof (M := B) (N := N)), ← push_inf (unitUp _),
    inf_pair, inf_eq_left.mpr hf.le_roof, inf_eq_right.mpr fits_root.le_roof]
  exact fixUp hf.maps_root

private lemma supOnto (B : Matrix I J (UltraGerm u ℂ)) (hg : Fits N G) :
    push (up B) (pairTape (rootTape N) G) ⊔ pairTape (roof N) (rootTape N) =
      pairTape (roof N) G := by
  rw [← fixUp (fits_root.maps_roof (M := B) (N := N)), ← push_sup,
    sup_pair, sup_eq_left.mpr hg.root_le, sup_eq_right.mpr fits_root.le_roof]
  exact fixUp hg.maps_roof

end ThermalShift

open ThermalShift

variable {X : Pack u I} {Y : Pack u J} {f : Matrix J I (UltraGerm u ℤ)}

theorem Pack.Inj.canopy (h : X.Inj K ξ Y f) (hx : X.Valid N) (hy : Y.Valid N) :
    ∃ Z : Pack u (I ⊕ J),
      Z.wt = Sum.elim X.wt Y.wt ∧ Z.Valid N ∧
      ((X.roof N).pair Y).Arrow K Z (fromBlocks 1 0 f 1) ∧
      (∀ r, Joint K ξ r Z.wt (Z.flag r) (((X.roof N).pair (Y.root N)).flag r)) ∧
      (∀ r, Z.flag r ⊓ ((X.roof N).pair (Y.root N)).flag r = (X.pair (Y.root N)).flag r) := by
  choose B hb hr cost using h.slot
  refine ⟨⟨_, fun r => push (up (B r)) (pairTape (X.flag r) (FlagInterpolation.roof N))⟩, rfl, ?_,
    ⟨?_,?_, fun r => ?_⟩, fun r => jointUp (hx r) fits_roof (cost r),
    fun r => infInj (B r) (hx r)⟩
  · exact fun r => ((hx r).pair fits_roof).push (unitUp _)
  · exact all_blocks .sub_one .zero h.small .sub_one
  · exact Weighted.fromBlocks .one (fun _ _ _ => rfl) h.weight .one
  · rw [fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _)]
    exact arrowInj (hb r) (hr r) (hy r)

theorem Pack.Onto.canopy (h : X.Onto K ξ Y f) (hx : X.Valid N) (hy : Y.Valid N) :
    ∃ Z : Pack u (I ⊕ J),
      Z.wt = Sum.elim X.wt Y.wt ∧ Z.Valid N ∧
      Z.Arrow K (X.pair (Y.root N)) (fromBlocks 1 0 (-f) 1) ∧
      (∀ r, Joint K ξ r Z.wt (Z.flag r) (((X.roof N).pair (Y.root N)).flag r)) ∧
      (∀ r, Z.flag r ⊔ ((X.roof N).pair (Y.root N)).flag r = ((X.roof N).pair Y).flag r) := by
  choose B hb hr cost using h.slot
  refine ⟨⟨_, fun r => push (up (B r)) (pairTape (rootTape N) (Y.flag r))⟩, rfl, ?_,
    ⟨?_,?_, fun r => ?_⟩, fun r => jointUp fits_root (hy r) (cost r),
    fun r => supOnto (B r) (hy r)⟩
  · exact fun r => (fits_root.pair (hy r)).push (unitUp _)
  · exact all_blocks .sub_one .zero h.small.neg .sub_one
  · have hn : Weighted X.wt Y.wt (-f) := h.weight.map' Neg.neg neg_zero
    exact Weighted.fromBlocks .one (fun _ _ _ => rfl) hn .one
  · rw [fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_neg _ (map_neg _)]
    exact arrowOnto (hb r) (hr r) (hx r)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
