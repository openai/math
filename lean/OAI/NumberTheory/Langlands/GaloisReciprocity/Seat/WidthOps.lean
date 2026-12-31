module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Generic radix operations

Consequences of the generic slot laws. Radix comparison on a
broad slot is exact. Order tests on reads need just one width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky}

section
variable (S : Seat R K) (C : R.Bundle) (q : Nat.Primes) (v w : ℝ)

@[simp] theorem rad_bot : S.rad C q v w ⊥ = ⊥ :=
  congrArg OrderDual.toDual (S.radixG C q v w).pull_top

@[simp] theorem rad_sup (x y : S.Ecut C w) :
    S.rad C q v w (x ⊔ y) = S.rad C q v w x ⊔ S.rad C q v w y :=
  congrArg OrderDual.toDual ((S.radixG C q v w).pull_inf _ _)

theorem rad_mono : Monotone (S.rad C q v w) :=
  fun _ _ h => (S.radixG C q v w).pull_mono h
end

variable {S : Seat R K} {C : R.Bundle} {F : Profile K.G} {v w : ℝ}

namespace Generic
variable (g : S.Generic)
include g

section
variable {x y : S.Ecut C w} {q : Nat.Primes} (hq : q ∈ S.t.uses)
include hq

theorem rad_le_slot (hv : 0 ≤ v) (h : v ≤ w) (hx : x ≤ S.slot C w F) :
    S.rad C q v w x ≤ S.slot C v F :=
  (S.rad_mono C q v w hx).trans_eq (g.rad_slot _ hq hv h F)

variable (hv : F.mass ≤ v) (h : v ≤ w)
include hv h

theorem rad_le_rad (hx : x ≤ S.slot C w F) (hy : y ≤ S.slot C w F) :
    S.rad C q v w x ≤ S.rad C q v w y ↔ x ≤ y := by
  refine ⟨fun he => ?_, fun he => S.rad_mono _ _ _ _ he⟩
  rw [← sup_eq_right]
  symm
  apply eq_of_le_of_rk_ge le_sup_right
  rw [← g.rk_rad _ hq hv h (sup_le hx hy), ← g.rk_rad _ hq hv h hy,
    rad_sup, sup_eq_right.mpr he]

theorem rad_eq_rad (hx : x ≤ S.slot C w F) (hy : y ≤ S.slot C w F) :
    S.rad C q v w x = S.rad C q v w y ↔ x = y := by
  rw [le_antisymm_iff, g.rad_le_rad hq hv h hx hy, g.rad_le_rad hq hv h hy hx,
    ← le_antisymm_iff]

theorem rad_inf (hx : x ≤ S.slot C w F) (hy : y ≤ S.slot C w F) :
    S.rad C q v w (x ⊓ y) = S.rad C q v w x ⊓ S.rad C q v w y := by
  refine eq_of_le_of_rk_ge (le_inf (S.rad_mono _ _ _ _ inf_le_left)
    (S.rad_mono _ _ _ _ inf_le_right)) ?_
  have k := rk_sup_add_rk_inf (S.rad C q v w x) (S.rad C q v w y)
  rw [← rad_sup, g.rk_rad _ hq hv h (sup_le hx hy),
    g.rk_rad _ hq hv h hx, g.rk_rad _ hq hv h hy] at k
  rw [g.rk_rad _ hq hv h (inf_le_left.trans hx)]
  linarith [rk_sup_add_rk_inf x y]

theorem rad_mask (hx : x ≤ S.slot C w F)
    {s : Set K.Z} (hs : MeasurableSet s) :
    S.rad C q v w (x ⊓ S.slot C w (F.restrict hs)) =
      S.rad C q v w x ⊓ S.slot C v (F.restrict hs) := by
  have h0 := F.mass_nonneg.trans hv
  rw [g.rad_inf hq hv h hx (g.slot_mono _ (h0.trans h) (restrict_le ..)),
    g.rad_slot _ hq h0 h]

theorem split_rad (hx : x ≤ S.slot C w F) :
    S.Split C F v (S.rad C q v w x) ↔ S.Split C F w x := by
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  rw [← g.rad_mask hq hv h hx, ← g.rad_mask hq hv h hx, ← rad_sup]
  exact g.rad_eq_rad hq hv h ((sup_le inf_le_left inf_le_left).trans hx) hx

end

section
variable {x y : S.Ink C} {W : ℝ}

theorem above_le_iff (hW : F.mass ≤ W)
    (hx : S.ReadAbove C F x W) (hy : S.ReadAbove C F y W)
    (hv : W < v) (hw : W < w) :
    x v ≤ y v ↔ x w ≤ y w := by
  obtain ⟨q,hq⟩ := g.usable
  wlog h : v ≤ w generalizing v w
  · exact (this hw hv (le_of_not_ge h)).symm
  rw [← hx.rad hq hv h, ← hy.rad hq hv h]
  exact g.rad_le_rad hq (hW.trans hv.le) h (hx.le_slot hw) (hy.le_slot hw)

theorem above_eq_iff (hW : F.mass ≤ W)
    (hx : S.ReadAbove C F x W) (hy : S.ReadAbove C F y W)
    (hv : W < v) (hw : W < w) :
    x v = y v ↔ x w = y w := by
  rw [le_antisymm_iff, g.above_le_iff hW hx hy hv hw,
    g.above_le_iff hW hy hx hv hw, ← le_antisymm_iff]

theorem above_eq_of_same (hW : F.mass ≤ W)
    (hx : S.ReadAbove C F x W) (hy : S.ReadAbove C F y W)
    (hs : S.Same C x y) (hv : W < v) :
    x v = y v := by
  obtain ⟨w,hw,eq⟩ := ((Filter.eventually_gt_atTop W).and hs).exists
  exact (g.above_eq_iff hW hx hy hv hw).mpr eq

theorem read_le_iff (hx : S.Read C F x) (hy : S.Read C F y)
    (hv : F.mass < v) (hw : F.mass < w) :
    x v ≤ y v ↔ x w ≤ y w :=
  g.above_le_iff le_rfl hx hy hv hw

theorem read_eq_iff (hx : S.Read C F x) (hy : S.Read C F y)
    (hv : F.mass < v) (hw : F.mass < w) :
    x v = y v ↔ x w = y w :=
  g.above_eq_iff le_rfl hx hy hv hw

theorem normal_le (hx : S.Normal C F x) (hy : S.Normal C F y)
    (hv : F.mass < v) : x v ≤ y v ↔ x ≤ y := by
  refine ⟨fun h w => ?_, fun h => h v⟩
  rcases le_or_gt w F.mass with hw | hw
  · rw [hx.bot hw]; exact bot_le
  · exact (g.read_le_iff hx.read hy.read hv hw).mp h

theorem normal_eq (hx : S.Normal C F x) (hy : S.Normal C F y)
    (hv : F.mass < v) : x v = y v ↔ x = y := by
  rw [le_antisymm_iff, g.normal_le hx hy hv, g.normal_le hy hx hv,
    ← le_antisymm_iff]

end
end Generic

variable {x y : S.Ink C} {W : ℝ}

theorem ReadAbove.mono (hx : S.ReadAbove C F x W) {V} (h : W ≤ V) :
    S.ReadAbove C F x V where
  le_slot hw := hx.le_slot (h.trans_lt hw)
  rad hq hv k := hx.rad hq (h.trans_lt hv) k
  split hw := hx.split (h.trans_lt hw)

theorem ReadAbove.congr (hx : S.ReadAbove C F x W)
    (h : ∀ w, W < w → x w = y w) : S.ReadAbove C F y W where
  le_slot hw := h _ hw ▸ hx.le_slot hw
  rad hq hv k := by rw [← h _ (hv.trans_le k), ← h _ hv, hx.rad hq hv k]
  split hw := h _ hw ▸ hx.split hw

theorem ReadAbove.sup (hx : S.ReadAbove C F x W) (hy : S.ReadAbove C F y W) :
    S.ReadAbove C F (x ⊔ y) W where
  le_slot hw := sup_le (hx.le_slot hw) (hy.le_slot hw)
  rad hq hv k := by rw [Pi.sup_apply, Pi.sup_apply, rad_sup, hx.rad hq hv k, hy.rad hq hv k]
  split hw := (hx.split hw).sup (hy.split hw)

theorem Read.sup (hx : S.Read C F x) (hy : S.Read C F y) :
    S.Read C F (x ⊔ y) := ReadAbove.sup hx hy

theorem read_bot (S : Seat R K) (C F) : S.Read C F ⊥ where
  le_slot _ := bot_le
  rad _ _ _ := S.rad_bot ..
  split _ _ _ := by simp

namespace Generic
variable (g : S.Generic)
include g

theorem read_fill (C F) : S.Read C F (S.fill C F) where
  le_slot _ := le_rfl
  rad hq hv k := g.rad_slot _ hq (F.mass_nonneg.trans hv.le) k F
  split hw := g.split_slot (F.mass_nonneg.trans hw.le) F

theorem above_inf (hW : F.mass ≤ W)
    (hx : S.ReadAbove C F x W) (hy : S.ReadAbove C F y W) :
    S.ReadAbove C F (x ⊓ y) W where
  le_slot hw := inf_le_left.trans (hx.le_slot hw)
  rad hq hv k := by
    have hw := hv.trans_le k
    rw [Pi.inf_apply, Pi.inf_apply,
      g.rad_inf hq (hW.trans hv.le) k (hx.le_slot hw) (hy.le_slot hw),
      hx.rad hq hv k, hy.rad hq hv k]
  split hw := g.split_inf (hW.trans hw.le) (hx.split hw) (hy.split hw)

theorem read_inf (hx : S.Read C F x) (hy : S.Read C F y) :
    S.Read C F (x ⊓ y) :=
  g.above_inf le_rfl hx hy

theorem above_widen {G : Profile K.G} (hW : G.mass ≤ W)
    (h : F.toFun ≤ᵐ[K.κ] G) (hx : S.ReadAbove C F x W) :
    S.ReadAbove C G x W where
  le_slot hw :=
    (hx.le_slot hw).trans (g.slot_mono _ (G.mass_nonneg.trans (hW.trans hw.le)) h)
  rad := hx.rad
  split hw := g.split_widen (hW.trans hw.le) h (hx.split hw)

theorem read_widen {G : Profile K.G} (h : F.toFun ≤ᵐ[K.κ] G) (hx : S.Read C F x) :
    S.Read C G x :=
  g.above_widen le_rfl h (hx.mono (mass_le h))

theorem above_shrink {G : Profile K.G} (hW : G.mass ≤ W)
    (h : F.toFun ≤ᵐ[K.κ] G) (hx : S.ReadAbove C G x W)
    (hsmall : ∀ {w}, W < w → x w ≤ S.slot C w F) :
    S.ReadAbove C F x W where
  le_slot := hsmall
  rad := hx.rad
  split hw := (g.recast_split (hW.trans hw.le) h (hsmall hw)).mp (hx.split hw)

theorem above_crop (hx : S.Read C F x) (G : Profile K.G) :
    S.ReadAbove C G (x ⊓ S.fill C G) (F ⊔ G).mass := by
  have l : F.toFun ≤ᵐ[K.κ] (F ⊔ G : Profile K.G) :=
    Filter.Eventually.of_forall fun _ => le_sup_left
  have r : G.toFun ≤ᵐ[K.κ] (F ⊔ G : Profile K.G) :=
    Filter.Eventually.of_forall fun _ => le_sup_right
  have hi := g.read_inf (g.read_widen l hx) (g.read_widen r (g.read_fill _ _))
  exact g.above_shrink le_rfl r hi (fun _ => inf_le_right)

end Generic

namespace ReadLaw
variable (r : S.ReadLaw)
include r

theorem crop (hx : S.Read C F x) (G) : S.Normal C G (S.crop C G x) :=
  r.resize _ (r.above_crop hx G)

theorem crop_eq (hx : S.Read C F x) {G : Profile K.G} (hw : (F ⊔ G).mass < w) :
    S.crop C G x w = x w ⊓ S.slot C w G :=
  r.resize_eq _ (r.above_crop hx G)
    (max_lt hw ((Profile.mass_le_mass le_sup_right).trans_lt hw))

theorem crop_eq' (hx : S.Read C F x) {G : Profile K.G}
    (h : G.toFun ≤ᵐ[K.κ] F) (hw : F.mass < w) :
    S.crop C G x w = x w ⊓ S.slot C w G :=
  r.crop_eq hx ((mass_both .rfl h).trans_lt hw)

theorem crop_mask (hx : S.Read C F x) {s : Set K.Z} (hs : MeasurableSet s)
    (hw : F.mass < w) :
    S.crop C (F.restrict hs) x w = x w ⊓ S.slot C w (F.restrict hs) :=
  r.crop_eq' hx (restrict_le ..) hw

end ReadLaw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
