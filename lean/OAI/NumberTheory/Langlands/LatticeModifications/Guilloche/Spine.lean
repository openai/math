module

public import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Voucher
public import OAI.NumberTheory.Langlands.Porthole.Core

/-!
# Split realization of vouchers

Ambient → quotient by null → summand.
Two realizations automatically balanced, pair realized on tensor product.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
open scoped Ac
universe u

variable {K : Ac.{u}} {X Y V W : K}

/-- Split model of fraction. -/
structure Spine (X V : K) where
  room : K
  e : Mor X room
  s : Mor room X
  se : s ≫ₐ e = aid room
  i : Mor V room
  r : Mor room V
  ir : i ≫ₐ r = aid V

namespace Spine

variable [Tensor K] (S : WireSys K)

private lemma rk_formula (f : Mor X Y) (p : S.pred X) :
    rk p = rk (p ⊓ S.pre f ⊥) + rk (S.map f p) :=
  S.len.add f p

private lemma rk_split (f : Mor X Y) (r : Mor Y X) (h : f ≫ₐ r = aid X) (p : S.pred X) :
    rk (S.map f p) = rk p := by
  have z : S.pre f ⊥ ≤ (⊥ : S.pred X) := by
    simpa only [← S.pre_seq, h, S.pre_aid] using
      S.pre_mono f (bot_le (a := S.pre r ⊥))
  symm
  simpa only [bot_unique z, inf_bot_eq, S.rk_bot, zero_add] using rk_formula S f p

variable (u : Spine X V) (v : Spine Y W)

lemma e_top : S.map u.e ⊤ = ⊤ := by
  apply top_unique
  simpa only [← S.map_seq, u.se, S.map_aid] using
    S.map_mono u.e (le_top (a := S.map u.s ⊤))

lemma rk_nil : rk (S.pre u.e ⊥) = S.mass X - S.mass u.room := by
  symm
  apply sub_eq_of_eq_add
  simpa only [top_inf_eq, u.e_top, S.rk_top] using rk_formula S u.e ⊤

private lemma rk_pre (p : S.pred u.room) :
    rk (S.pre u.e p) = rk (S.pre u.e ⊥) + rk p := by
  simpa only [← S.pre_inf, inf_bot_eq, S.map_pre, u.e_top, top_inf_eq] using
    rk_formula S u.e (S.pre u.e p)

lemma rk_ink :
    rk (S.pre u.e (S.map u.i ⊤)) = rk (S.pre u.e ⊥) + S.mass V := by
  rw [rk_pre, rk_split _ _ _ u.ir, S.rk_top]

/-- Product along coherence isomorphism. -/
abbrev product {Z : K} (m : IsoA (X ⊗ₒ Y) Z) : Spine Z (V ⊗ₒ W) where
  room := u.room ⊗ₒ v.room
  e := m.inv ≫ₐ u.e ⊗ₐ v.e
  s := u.s ⊗ₐ v.s ≫ₐ m.hom
  se := by simp [tMap_seq_tMap, u.se, v.se]
  i := u.i ⊗ₐ v.i
  r := u.r ⊗ₐ v.r
  ir := by simp [tMap_seq_tMap, u.ir, v.ir]

private lemma left (p : S.pred u.room) :
    S.ten.cyl Y (S.pre u.e p) ⊔ S.ten.lcyl X (S.pre v.e ⊥) =
    S.pre (u.e ⊗ₐ v.e) (S.ten.cyl v.room p) := by
  have eqn (a : S.pred X) :
      S.map (X ◁ₐ v.e) (S.ten.cyl Y a) = S.ten.cyl v.room a := by
    refine le_antisymm (S.ten.cyl_nat ..) ?_
    simpa [← S.map_seq, ← wl_seq, v.se] using S.map_mono (X ◁ₐ v.e) (S.ten.cyl_nat v.s a)
  rw [← wl_seq_wr, S.pre_seq, ← S.ten.cyl_pre, ← eqn, S.pre_map, sup_comm,
    S.ten.lcyl_pre, S.ten.lcyl_bot]

private lemma right (p : S.pred v.room) :
    S.ten.cyl Y (S.pre u.e ⊥) ⊔ S.ten.lcyl X (S.pre v.e p) =
    S.pre (u.e ⊗ₐ v.e) (S.ten.lcyl u.room p) := by
  have eqn (a : S.pred Y) :
      S.map (u.e ▷ₐ Y) (S.ten.lcyl X a) = S.ten.lcyl u.room a := by
    refine le_antisymm (S.ten.lcyl_nat ..) ?_
    simpa [← S.map_seq, ← wr_seq, u.se] using S.map_mono (u.e ▷ₐ Y) (S.ten.lcyl_nat u.s a)
  rw [← wr_seq_wl, S.pre_seq, ← S.ten.lcyl_pre, ← eqn, S.pre_map,
    S.ten.cyl_pre, S.ten.cyl_bot]

private lemma meet :
    S.ten.cyl v.room (S.map u.i ⊤) ⊓ S.ten.lcyl u.room (S.map v.i ⊤)
      = S.map (u.i ⊗ₐ v.i) ⊤ := by
  have eqn (p : S.pred v.room) :
      S.pre (u.i ▷ₐ v.room) (S.ten.lcyl u.room p) = S.ten.lcyl V p := by
    refine le_antisymm ?_ (S.map_le_iff.mp (S.ten.lcyl_nat ..))
    simpa [← S.pre_seq, ← wr_seq, u.ir] using
      S.pre_mono (u.i ▷ₐ v.room) (S.map_le_iff.mp (S.ten.lcyl_nat u.r p))
  rw [S.ten.cyl_map, S.ten.cyl_top, ← S.map_pre, eqn, S.ten.lcyl_map,
    S.ten.lcyl_top, ← S.map_seq, wl_seq_wr]

section pull
variable {J C : Ac.{u}} [Tensor J] [Abel C] [Measured C]
  {F : AF K C} (p : Porthole F) (T : TFun J K) {A B : J}
  (u : Spine (T A) V) (v : Spine (T B) W)

/-- Voucher realized by the spine. -/
def voucher : Voucher (p.pull T).sys A where
  ink := p.sys.pre u.e (p.sys.map u.i ⊤)
  nil := p.sys.pre u.e ⊥

abbrev multiply : Spine (T (A ⊗ₒ B)) (V ⊗ₒ W) := u.product v (T.mul A B)

private lemma sum (a : p.sys.pred (T A)) (b : p.sys.pred (T B)) :
    (p.pull T).sys.ten.cyl B (X := A) a ⊔ (p.pull T).sys.ten.lcyl A b =
      p.sys.pre (T.mul A B).inv
        (p.sys.ten.cyl (T B) a ⊔ p.sys.ten.lcyl (T A) b) := by
  rw [← p.sys.map_hom, p.sys.map_sup]
  apply congrArg₂ (· ⊔ ·) rfl
  exact TensorPP.pull_lcyl ..

private lemma nil_mul :
    ((u.voucher p T).pair (v.voucher p T)).nil = ((u.multiply T v).voucher p T).nil := by
  refine (sum p T (p.sys.pre u.e ⊥) (p.sys.pre v.e ⊥)).trans ?_
  rw [left, p.sys.ten.cyl_bot, ← p.sys.pre_seq]
  rfl

private lemma left_mul :
    (u.voucher p T).left (v.voucher p T) =
      p.sys.pre (u.multiply T v).e (p.sys.ten.cyl v.room (p.sys.map u.i ⊤)) := by
  refine (sum p T (p.sys.pre u.e (p.sys.map u.i ⊤)) (p.sys.pre v.e ⊥)).trans ?_
  rw [left, ← p.sys.pre_seq]

private lemma right_mul :
    (u.voucher p T).right (v.voucher p T) =
      p.sys.pre (u.multiply T v).e (p.sys.ten.lcyl u.room (p.sys.map v.i ⊤)) := by
  refine (sum p T (p.sys.pre u.e ⊥) (p.sys.pre v.e (p.sys.map v.i ⊤))).trans ?_
  rw [right, ← p.sys.pre_seq]

/-- Tensor formula. -/
theorem pair :
    (u.voucher p T).pair (v.voucher p T) = (u.multiply T v).voucher p T := by
  refine Voucher.ext ?_ (u.nil_mul p T v)
  change _ ⊓ _ = _
  rw [left_mul, right_mul]
  refine (p.sys.pre_inf ..).symm.trans ?_
  rw [meet]
  rfl

theorem mass_room : (u.voucher p T).room = p.sys.mass u.room := by
  change p.sys.mass (T A) - rk (p.sys.pre u.e ⊥) = _
  rw [rk_nil, sub_sub_cancel]

theorem mass_worth : (u.voucher p T).worth = p.sys.mass V :=
  sub_eq_iff_eq_add'.mpr (u.rk_ink p.sys)

private lemma rk_lcyl (X : K) (p : S.pred Y) :
    rk (S.ten.lcyl X p) = S.mass X * rk p := by
  unfold TensorPP.lcyl
  rw [rk_split _ _ _ (tBraid Y X).hom_inv, S.rk_cyl, mul_comm]

theorem balanced : (u.voucher p T).Balanced (v.voucher p T) := by
  constructor
  · rw [mass_room, mass_room, ← p.sys.mass_tensor, pair]
    exact (u.multiply T v).rk_nil p.sys
  · rw [mass_room, mass_worth, pair, left_mul]
    refine ((u.multiply T v).rk_pre p.sys _).trans ?_
    rw [p.sys.rk_cyl, rk_split _ _ _ u.ir]
    rfl
  · rw [mass_room, mass_worth, pair, right_mul]
    refine ((u.multiply T v).rk_pre p.sys _).trans ?_
    rw [rk_lcyl, rk_split _ _ _ v.ir]
    rfl
  · rw [mass_worth, mass_worth, pair, ← p.sys.mass_tensor]
    exact (u.multiply T v).rk_ink p.sys

end pull

end Spine

variable {J C : Ac.{u}} [Tensor J] [Tensor K] [Abel C] [Measured C]
  {F : AF K C} (p : Porthole F) (T : TFun J K) {A B : J}

/-- V identifies with P/N via q. -/
structure Redeems (a : Voucher (p.pull T).sys A) (q : Mor (T A) V) : Prop where
  le : a.nil ≤ a.ink
  onto : p.sys.map q a.ink = ⊤
  ker : a.nil = a.ink ⊓ p.sys.pre q ⊥

/-- Using q, q', ambient-operation f descends to g. -/
structure Descends (a : Voucher (p.pull T).sys A) (b : Voucher (p.pull T).sys B)
    (q : Mor (T A) V) (q' : Mor (T B) W) (f : Mor A B) (g : Mor V W) : Prop where
  ink : (p.pull T).sys.map f a.ink ≤ b.ink
  nil : (p.pull T).sys.map f a.nil ≤ b.nil
  comm : a.ink ≤ p.sys.pre (T.map f ≫ₐ q' - q ≫ₐ g) ⊥

/-- Ambient element in P redeeming to g. -/
structure Lifts (a : Voucher (p.pull T).sys A) (q : Mor (T A) V)
    (f : Mor X (T A)) (g : Mor X V) : Prop where
  ink : p.sys.map f ⊤ ≤ a.ink
  comm : f ≫ₐ q = g

namespace Spine

/-- Redemption map. -/
def redeem (u : Spine X V) : Mor X V := u.e ≫ₐ u.r

variable (u : Spine (T A) V) (v : Spine (T B) W)

lemma redeem_multiply :
    (u.multiply T v).redeem = (T.mul A B).inv ≫ₐ u.redeem ⊗ₐ v.redeem := by
  simp only [redeem, multiply, product, Mor.seq_assoc, tMap_seq_tMap]

lemma redeems : Redeems p T (u.voucher p T) u.redeem := by
  constructor
  · exact p.sys.pre_mono u.e bot_le
  · change p.sys.map _ (p.sys.pre u.e (p.sys.map u.i ⊤)) = ⊤
    rw [redeem, p.sys.map_seq, p.sys.map_pre, u.e_top, top_inf_eq,
        ← p.sys.map_seq, u.ir, p.sys.map_aid]
  · change p.sys.pre u.e ⊥ = p.sys.pre u.e (p.sys.map u.i ⊤) ⊓ p.sys.pre _ ⊥
    rw [redeem, p.sys.pre_seq, ← p.sys.pre_inf, ← p.sys.map_pre,
        ← p.sys.pre_seq, u.ir, p.sys.pre_aid, p.sys.map_bot]

lemma lifts {f : Mor X (T A)} {g : Mor X V} (h : f ≫ₐ u.e = g ≫ₐ u.i) :
    Lifts p T (u.voucher p T) u.redeem f g := by
  constructor
  · change p.sys.map f ⊤ ≤ p.sys.pre u.e (p.sys.map u.i ⊤)
    rw [← p.sys.map_le_iff, ← p.sys.map_seq, h, p.sys.map_seq]
    exact p.sys.map_mono _ le_top
  · rw [redeem, ← Mor.seq_assoc, h, Mor.seq_assoc, u.ir]
    simp

lemma descends {f : Mor A B} {g : Mor V W}
    (m : Mor u.room v.room)
    (he : T.map f ≫ₐ v.e = u.e ≫ₐ m)
    (hi : u.i ≫ₐ m = g ≫ₐ v.i) :
    Descends p T (u.voucher p T) (v.voucher p T) u.redeem v.redeem f g := by
  constructor
  · change p.sys.map (T.map f) (p.sys.pre u.e (p.sys.map u.i ⊤))
      ≤ p.sys.pre v.e (p.sys.map v.i ⊤)
    rw [← p.sys.map_le_iff, ← p.sys.map_seq, he, p.sys.map_seq, p.sys.map_pre, u.e_top,
        top_inf_eq, ← p.sys.map_seq, hi, p.sys.map_seq]
    exact p.sys.map_mono _ le_top
  · change p.sys.map (T.map f) (p.sys.pre u.e ⊥) ≤ p.sys.pre v.e ⊥
    rw [← p.sys.map_le_iff, ← p.sys.map_seq, he, p.sys.map_seq, p.sys.map_pre, inf_bot_eq,
        p.sys.map_bot]
  · change p.sys.pre u.e (p.sys.map u.i ⊤) ≤ p.sys.pre _ ⊥
    unfold redeem
    rw [← Mor.seq_assoc, he, Mor.seq_assoc, Mor.seq_assoc,
        ← Mor.seq_sub, p.sys.pre_seq]
    apply p.sys.pre_mono
    rw [p.sys.map_le_iff, ← p.sys.pre_seq, Mor.seq_sub,
        ← Mor.seq_assoc, hi, Mor.seq_assoc, v.ir, ← Mor.seq_assoc, u.ir]
    simp

end Spine
end OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
