module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.SkinTools
public import OAI.NumberTheory.Langlands.Ripcord
public import OAI.NumberTheory.Langlands.Stripe

/-!
# Archive pages

Flags on the passive register used in the initial archive, and the
survivors needed at the center in case W.

Within low and within high, page calibrations are based on two identities:

* Low (negative token): adding the full reading of a common stripe
  gives a cohyperplane reading in it.
* High (positive reading): adding X-prefix gives a line reading in
  the X-suffix stripe.

The low stripe need not be the X prefix.

Scalar versions of line and cohyperplane suffice even when the section
is coupled across the coefficient base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Function

variable {p : ℕ} [Fact p.Prime]

/-- Word-prefix frame conditioned on a stripe function. -/
private lemma onLabel {Ω A C : Type} [Nonempty Ω] (R : Reading Ω)
    (a : Ω → A) (h : ∀ v w, R.part.same v w ↔ a v = a w)
    (d : Ω → C) (he : Equip (fun x => (a x, d x))) :
    Equip (fun x => (R.part.label x, d x)) := by
  let f : R.part.Label → A := Quotient.lift a fun _ _ => (h ..).mp
  have hf : Bijective f := by
    constructor
    · intro i j e
      obtain ⟨v, rfl⟩ := R.part.label_surjective i
      obtain ⟨w, rfl⟩ := R.part.label_surjective j
      exact Quotient.sound ((h v w).mpr e)
    · intro y
      obtain ⟨x, e⟩ := he.surjective (y, d (Classical.ofNonempty))
      exact ⟨R.part.label x, congrArg Prod.fst e⟩
  let e := Equiv.ofBijective f hf
  have hfn : (fun x => (R.part.label x, d x)) =
      (e.symm.prodCongr (.refl _)) ∘ (fun x => (a x, d x)) := by
    funext x
    exact Prod.ext (e.symm_apply_apply _).symm rfl
  rw [hfn]
  exact (Equip.equiv _).comp he

lemma Stage.xle (s : Stage) : s.kx ≤ s.b := s.kx_le.trans s.ky_lt.le

namespace Blocks

open Combinatorics.Langlands

variable {B : Blocks p} {s : Stage} {J : ℕ}

def getX : B.Tape s J →+ Canister p B.X s.b where
  toFun w i := w (.inl i)
  map_zero' := rfl
  map_add' _ _ := rfl

def getY : B.Tape s J →+ B.Letter s.b where
  toFun w u := w (.inr (.inl u))
  map_zero' := rfl
  map_add' _ _ := rfl

def setX (J : ℕ) : Canister p B.X s.b →+ B.Tape s J where
  toFun z := Sum.elim z 0
  map_zero' := by ext (_|_) <;> rfl
  map_add' _ _ := by
    ext (_|_)
    · rfl
    · exact (zero_add _).symm

def setY (J : ℕ) : B.Letter s.b →+ B.Tape s J where
  toFun z := Sum.elim 0 (Sum.elim z 0)
  map_zero' := by ext (_|_|_) <;> rfl
  map_add' _ _ := by
    ext (_|_|_)
    · exact (zero_add _).symm
    · rfl
    · exact (zero_add _).symm

lemma getX_setX (J : ℕ) (z : Canister p B.X s.b) :
    getX (setX (s := s) J z) = z := rfl

lemma getY_setX (J : ℕ) (z : Canister p B.X s.b) :
    getY (setX (s := s) J z) = 0 := rfl

lemma getY_setY (J : ℕ) (z : B.Letter s.b) :
    getY (setY (s := s) J z) = z := rfl

lemma getX_setY (J : ℕ) (z : B.Letter s.b) :
    getX (setY (s := s) J z) = 0 := rfl

def shear (m : Matrix B.Y B.X ℤ_[p]) : Equiv.Perm (B.Tape s J) where
  toFun w := w + setY J (whirl m (getX w))
  invFun w := w - setY J (whirl m (getX w))
  left_inv w := by beta_reduce; rw [map_add, getX_setY, add_zero, add_sub_cancel_right]
  right_inv w := by beta_reduce; rw [map_sub, getX_setY, sub_zero, sub_add_cancel]

lemma getX_shear (m) (w : B.Tape s J) : getX (shear m w) = getX w := by
  rw [shear, Equiv.coe_fn_mk, map_add, getX_setY, add_zero]

lemma getY_shear (m) (w : B.Tape s J) : getY (shear m w) = getY w + whirl m (getX w) := by
  rw [shear, Equiv.coe_fn_mk, map_add, getY_setY]

def cordX (B : Blocks p) (s : Stage) (J : ℕ) :
    Ripcord (B.Tape s J) (Canister p B.X s.b) where
  Rest := (B.Y ⊕ B.U ⊕ Fin J) → ReelDigit p s.b
  e := Equiv.sumArrowEquivProdArrow ..

lemma equipX : Equip (getX (B := B) (s := s) (J := J)) := (B.cordX s J).equip
lemma equipY : Equip (getY (B := B) (s := s) (J := J)) :=
  Equip.of_shift _ (fun a => ⟨setY J a, fun w => by rw [map_add, getY_setY]⟩)

def suffY {k} (P : Pattern p B.Y s.b k) (w : B.Tape s J) :=
  P.tail (getY w)

lemma equip_suffY {k} (P : Pattern p B.Y s.b k) :
    Equip (suffY (J := J) (s := s) P) :=
  Equip.prod_snd.comp ((Equip.equiv P.equiv).comp equipY)

def readX (B : Blocks p) (s : Stage) (J : ℕ) : B.Tape s J → Canister p B.X s.kx :=
  trim s.xle ∘ getX

lemma equip_readX : Equip (B.readX s J) :=
  Equip.prod_fst.comp ((Equip.equiv (Pattern.arbitrary s.xle).equiv).comp equipX)

variable (B s J) in
def high : Stripe (B.Tape s J) (Unit → Canister p B.X (s.b-s.kx)) where
  base := equip_readX.read
  x w _ := (Pattern.arbitrary s.xle).tail (getX w)
  equip := by
    apply onLabel _ (B.readX s J) (fun _ _ => .rfl)
    exact (((Equip.equiv (.refl _)).prodMap (Equip.equiv (Equiv.funUnique ..).symm)).comp
      ((Equip.equiv (Pattern.arbitrary s.xle).equiv).comp equipX))

lemma high_full : (B.high s J).full = (B.cordX s J).pos := by
  ext w v
  let P : Pattern p B.X s.b s.kx := .arbitrary s.xle
  rw [Stripe.full_same]
  change ((P.equiv (getX w)).1 = (P.equiv (getX v)).1 ∧
    (Equiv.funUnique ..).symm (P.equiv (getX w)).2 =
    (Equiv.funUnique ..).symm (P.equiv (getX v)).2) ↔ getX w = getX v
  rw [Equiv.apply_eq_iff_eq, ← Prod.ext_iff, P.equiv.apply_eq_iff_eq]

variable {ε : ℝ} (t : B.Skins s ε)

lemma Skins.fob_equip : Equip t.fob :=
  Equip.of_shift _ fun a => by
    obtain ⟨z, rfl⟩ := trim_surjective t.x.le a
    exact ⟨_, fun _ => t.fob_shift ..⟩

def Skins.lowStripe (J : ℕ) : Stripe (B.Tape s J) (Unit → Canister p B.X s.kx) where
  base := ⊥
  x w _ := t.fob (getX w)
  equip := by
    apply onLabel _ (fun _ => ()) (by intros; simp)
    exact (Equip.equiv (Equiv.punitProd _).symm).comp
      ((Equip.equiv (Equiv.funUnique ..).symm).comp (t.fob_equip.comp equipX))

variable {j : Fin B.r}

namespace Helper

variable (r : B.Helper j) (u : B.Y)

lemma equip_value : Equip (r.value t u) :=
  Equip.of_shift _ fun a => by
    obtain ⟨d, rfl⟩ := r.onto u a
    exact ⟨_, fun _ => r.value_trailing _ _ _ d⟩

def cord (J : ℕ) : Ripcord (B.Tape s J) (ReelDigit p (s.b-s.kx)) :=
  .fromShift (fun w => r.value t u (getX w))
    (fun a => setX J (trailing (Nat.sub_le s.b s.kx) (r.onto u a).choose))
    (fun a w => by rw [map_add, getX_setX, value_trailing, (r.onto u a).choose_spec])

lemma cord_fits : (r.cord t u J).Fits (B.high s J).base
    ((B.high s J).line (r.row _ u)) where
  miss := by
    intro w v h
    change (r.cord t u J).neg.part.same w v at h
    rw [cord, Ripcord.neg_same_fromShift] at h
    change trim s.xle (getX w) = trim s.xle (getX v)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, h, map_sub, getX_setX, getX_setX,
      map_sub, trim_trailing, trim_trailing, sub_self]
  same w v := by
    rw [Stripe.line_same]
    apply and_congr_right
    intro h
    let P : Pattern p B.X s.b s.kx := .arbitrary s.xle
    rw [show (r.cord t u J).digit = (r.value t u) ∘ getX from rfl, comp_apply, comp_apply]
    rw [← sub_eq_zero, value_sub t r u P _ _ h, sub_eq_zero]
    exact ⟨fun e => e (), fun e _ => e⟩

lemma cord_pos_le : (r.cord t u J).pos ≤ (B.cordX s J).pos := by
  intro w v h
  exact congrArg (r.value t u) (show getX w = getX v from h)

lemma shear_digit (m) (w : B.Tape s J) :
    (r.cord t u J).digit (shear m w) = (r.cord t u J).digit w :=
  congrArg (r.value t u) (getX_shear ..)

end Helper

lemma Skins.lowFull_same (w v : B.Tape s J) :
    (t.lowStripe J).full.part.same w v ↔ t.fob (getX w) = t.fob (getX v) := by
  rw [Stripe.full_same]
  exact ⟨fun e => congrFun e.2 (), fun e => ⟨trivial, funext (fun _ => e)⟩⟩

namespace Low

variable (l : B.Low j) (u : B.Y)

def cord (J : ℕ) : Ripcord (B.Tape s J) (ReelDigit p s.kx) :=
  .fromShift (fun w => l.proj s.kx u (t.fob (getX w))) (fun a => setX J (l.shift t u a))
    (fun _ _ => by rw [map_add, getX_setX, proj_fob_shift])

lemma diff_of_neg {w v : B.Tape s J} (h : (l.cord t u J).neg.part.same w v) :
    w - v = setX J (l.shift t u ((l.cord t u J).digit w)) -
      setX J (l.shift t u ((l.cord t u J).digit v)) := by
  rw [cord, Ripcord.neg_same_fromShift] at h
  exact h

lemma diffX_of_neg {w v : B.Tape s J} (h : (l.cord t u J).neg.part.same w v) :
    getX w - getX v =
      l.shift t u ((l.cord t u J).digit w) - l.shift t u ((l.cord t u J).digit v) := by
  rw [← map_sub, l.diff_of_neg t u h, map_sub, getX_setX, getX_setX]

lemma sameY_of_neg {w v : B.Tape s J} (h : (l.cord t u J).neg.part.same w v) :
    getY w = getY v := by
  rw [← sub_eq_zero, ← map_sub, l.diff_of_neg t u h,
    map_sub, getY_setX, getY_setX, sub_self]

lemma neg_ge : (B.cordX s J).neg ≤ (l.cord t u J).neg := by
  intro w v h
  change (fun i => w (.inr i)) = (fun i => v (.inr i))
  funext i
  rw [← sub_eq_zero, ← Pi.sub_apply, l.diff_of_neg t u h]
  exact sub_self 0

lemma low_same (w v : B.Tape s J) :
    ((t.lowStripe J).coHyp (l.col s.kx u)).part.same w v ↔
      ∃ a : ReelDigit p s.kx, t.fob (getX w) - t.fob (getX v) = a • l.col s.kx u := by
  rw [Stripe.coHyp_same]
  exact ⟨fun h => h.2 (), fun h => ⟨trivial, fun _ => h⟩⟩

lemma cord_fits : (l.cord t u J).Fits
    ((t.lowStripe J).coHyp (l.col s.kx u)) (t.lowStripe J).full where
  miss := by
    intro w v h
    have e := l.diffX_of_neg t u h
    rw [sub_eq_sub_iff_add_eq_add] at e
    have e' := congrArg t.fob e
    rw [add_comm (l.shift _ _ _), l.fob_shift, l.fob_shift] at e'
    refine (l.low_same t u w v).mpr ⟨(l.cord t u J).digit w - (l.cord t u J).digit v, ?_⟩
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, e', add_comm]
  same w v := by
    rw [t.lowFull_same, l.low_same]
    change _ ↔ _ ∧ l.proj s.kx u (t.fob (getX w)) = l.proj s.kx u (t.fob (getX v))
    constructor
    · intro e
      rw [e]
      exact ⟨⟨0, by rw [sub_self, zero_smul]⟩, rfl⟩
    · rintro ⟨⟨a, e⟩, h⟩
      rw [← sub_eq_zero, ← map_sub, e, proj_smul_col] at h
      rw [← sub_eq_zero, e, h, zero_smul]

end Low

/-- The set of differences along a reading's fibers. -/
def differences {Ω A : Type} [Sub A] (r : Reading Ω) (g : Ω → A) : Set A :=
  {d | ∃ w v, r.part.same w v ∧ g w - g v = d}

/-- Carry controls differences on a main edge (applies to either prefix length). -/
private lemma carry_main {k} (P : B.Fill s k)
    (l : B.Low j) (m : Matrix B.Y B.X ℤ_[p]) (u : B.Y)
    (y' : B.Tape s J → B.Letter s.b)
    (hy : ∀ w v, (l.cord t u J).neg.part.same w v → y' w = y' v) :
    logSize (differences (l.cord t u J).neg (fun w =>
      P.pattern.tail (y' w + whirl m (getX w)))) ≤
      logSize (t.x.carries P (m * t.α * l.c)) := by
  apply logSize_le_of_injOn (trailing (Nat.sub_le s.b k)) _ (trailing_injective _).injOn
  rintro _ ⟨w, v, h, rfl⟩
  beta_reduce
  rw [hy w v h]
  exact l.mixed_carry t P _ _ _ m _ _ _ (l.diffX_of_neg t u h)

lemma Skins.fitsMain.cost {t : B.Skins s ε} {l : B.Low j} {m} (h : t.fitsMain l m)
    (u : B.Y) (J : ℕ) :
    logSize (differences (l.cord t u J).neg (fun w =>
      suffY t.y.pattern (shear m w))) ≤ ε * s.b := by
  simp_rw [suffY, getY_shear]
  exact (carry_main t t.y l m u _ (fun _ _ => l.sameY_of_neg t u)).trans h

lemma Skins.fitsHelper.cost {j'} {t : B.Skins s ε} {l : B.Low j} {r : B.Helper j'}
    (h : t.fitsHelper l r) (u v : B.Y) (J : ℕ) :
    logSize (differences (l.cord t u J).neg (r.cord t v J).digit) ≤ ε * s.b := by
  have hk := (carry_main (J := J) t t.x l r.a u (fun _ => 0)
    (fun _ _ _ => rfl)).trans h
  simp only [zero_add] at hk
  apply le_trans _ hk
  apply le_trans _ (logSize_image_le (fun z => z v) _)
  apply logSize_mono _ (Set.toFinite _)
  rintro _ ⟨w, w', h, rfl⟩
  exact ⟨_, ⟨w, w', h, rfl⟩, rfl⟩

lemma tape_card : Nat.card (B.Tape s J) =
    p ^ (s.b * Fintype.card (B.Ax J)) := by
  rw [Tape, Nat.card_fun, reelCard, pow_mul, Nat.card_eq_fintype_card]

lemma Low.helper_dvd (l : B.Low j) (u : B.Y) :
    Nat.card (ReelDigit p (s.b - s.kx)) ∣ Nat.card (l.cord t u J).Rest := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.card_pos (α := ReelDigit p s.kx))
  conv_rhs => rw [← Nat.card_prod]
  rw [← Nat.card_congr (l.cord t u J).e,
    reelCard, reelCard, ← pow_add, tape_card]
  apply pow_dvd_pow
  rw [Nat.add_sub_of_le s.xle]
  exact Nat.le_mul_of_pos_right _ Fintype.card_pos

lemma letter_card (B : Blocks p) (k) : Nat.card (B.Letter k) = p ^ (k * B.s) := by
  rw [Letter, Y, Nat.card_fun, reelCard, Nat.card_fin, pow_mul]

lemma Low.main_dvd (l : B.Low j) (u : B.Y) :
    Nat.card (B.Letter (s.b - s.ky)) ∣ Nat.card (l.cord t u J).Rest := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.card_pos (α := ReelDigit p s.kx))
  conv_rhs => rw [← Nat.card_prod]
  rw [← Nat.card_congr (l.cord t u J).e,
    reelCard, letter_card, ← pow_add, tape_card]
  apply pow_dvd_pow
  calc
    _ ≤ s.b * (1 + B.s) := by
      rw [mul_add, mul_one]
      exact Nat.add_le_add s.xle (Nat.mul_le_mul_right _ (Nat.sub_le ..))
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      simp only [Ax, U, Y, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      omega

end Blocks
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
