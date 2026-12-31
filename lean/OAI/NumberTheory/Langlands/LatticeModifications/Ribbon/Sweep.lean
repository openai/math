module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Dance
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices

/-!
# Cost-separated yaws at the base of the annual comparison

Fix unary slot, joint sticker, shape widths, aperture. Vary yaw cost on
that slot. We need that the **unmasked identity** gets paid for
pointwise-dominant costs, that the payment maps sequence properly, and that
such a payment vanishes if it consumes an entire width. Here: these
basic rules imply step laws for prices between zero and the scalar.

We record them in the annual comparison's own language so no downstream
geometers need know how to construct the payment maps.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Supply Wall Rees Sleeve Lab AG Pillar
open scoped Ac

variable {r : Roster} {S : Wall.Shape r} {I : Type} {M : Machine I}
    {x y : Pod S M} {H : Heart} {K : Type}
    (B : Bourse x y H K) (q : Batch M.N)

structure Sweep {A : Type} {T : Type*} (sketch : A → Seat x y) (ok : A → Prop)
    (fee : A → T → ℝ) (W : ℝ) : Prop where
  pays {a b} :
    ok a → ok b → fee b ≤ fee a →
      B.pays _ _ (steady q (sketch a) (sketch b))
  seq {a b c} :
    ok a → ok b → ok c → fee b ≤ fee a → fee c ≤ fee b →
      B.base.map (steady q (sketch a) (sketch b)) ≫ₐ
        B.base.map (steady q (sketch b) (sketch c)) =
        B.base.map (steady q (sketch a) (sketch c))
  zero {a b} :
    ok a → ok b → fee b ≤ fee a → (∀ i, fee b i + W ≤ fee a i) →
      B.base.map (steady q (sketch a) (sketch b)) = 0

variable {B q}

variable {σ : Type} {O : Orchard σ} {F : Face} {Q : Counter S F}

def toll (X : O.Prices Q) (a : Q.Yaw) : O.Fee :=
  X.read (Q.costs.cost (qr a))

/-- Discrete excursion from zero to full scalar, priced on the unary card. -/
structure Hue (X : O.Prices Q) (ray : ℚ → Q.Yaw) (n : ℕ) : Prop where
  good : X.Good
  bounds : ∃ e,
    (∀ s, Q.costs.cost (qr (ray s)) = (s : ℝ) • e) ∧
    VDivR.Effective e ∧ VDivR.Effective (n • VDivR.scalar _ - e)

variable {ray : ℚ → Q.Yaw} {n : ℕ} {X : O.Prices Q}

namespace Hue

lemma beat_toll (g : X.Good) (a : Q.Yaw) (z : ℚ) (i : O.S) :
    toll X (a + beat Q z) i = toll X a i + z * X.depth := by
  rw [toll,map_add,map_add,cost_beat,map_add,map_smul,g.scalar]
  rfl

variable (u : Hue X ray n)
include u

lemma down {s t : ℚ} (st : t ≤ s) : toll X (ray t) ≤ toll X (ray s) := by
  obtain ⟨e,h,nn,_⟩ := u.bounds
  rw [toll,toll,h,h,map_smul,map_smul]
  exact fun i => mul_le_mul_of_nonneg_right (Rat.cast_le.mpr st) (u.good.nonneg.mpr nn i)

lemma up {d : ℚ} (pos : 0 ≤ d) (s : ℚ) :
    toll X (ray s) ≤ toll X (ray (s-d) + beat Q (d*n)) := by
  obtain ⟨e,h,_,bd⟩ := u.bounds
  have k := u.good.nonneg.mpr bd
  rw [map_sub,map_nsmul,u.good.scalar,sub_nonneg] at k
  intro i
  have k' : X.read e i ≤ n * X.depth := by simpa [nsmul_eq_mul] using k i
  rw [beat_toll u.good,toll,toll,h,h,map_smul,map_smul,Rat.cast_mul,Rat.cast_natCast,
      Rat.cast_sub,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  rw [mul_assoc,sub_mul,sub_add,le_sub_iff_add_le,add_le_iff_nonpos_right,sub_nonpos]
  exact mul_le_mul_of_nonneg_left k' (Rat.cast_nonneg.mpr pos)

lemma gap {s t d : ℚ} {W : ℝ} (pay : W ≤ (d : ℝ)*n*X.depth) (l : t ≤ s) (i) :
    toll X (ray t) i + W ≤ toll X (ray s + beat Q (d*n)) i := by
  rw [beat_toll u.good,Rat.cast_mul,Rat.cast_natCast]
  exact add_le_add (u.down l i) pay

end Hue

theorem Sweep.step {sketch : Q.Yaw → Seat x y} {ok : Q.Yaw → Prop} {W : ℝ}
    (sw : Sweep B q sketch ok (toll X) W)
    (u : Hue X ray n)
    {d z : ℚ} (pos : 0 ≤ d)
    (win : W ≤ (d : ℝ)*n*X.depth)
    (spots : ∀ {s}, Room d z s → ok (ray s))
    (bumps : ∀ {s}, Room d z s → ok (ray s + beat Q (d*n))) :
    Step B q (sketch <| ray ·) (sketch <| ray · + beat Q (d*n)) d z where
  pays hs nn l := sw.pays (spots hs) (spots ⟨nn,l.trans hs.2⟩) (u.down l)
  seq hs nn l := sw.seq (spots hs) (spots ⟨nn,l.trans hs.2⟩)
    (spots ⟨le_rfl,hs.1.trans hs.2⟩) (u.down l) (u.down nn)
  extra hs nn := sw.pays (bumps ⟨nn,(sub_le_self _ pos).trans hs.2⟩) (spots hs) (u.up pos _)
  zero {s t} hs nn l := by
    have k := l.trans (sub_le_self _ pos)
    have hb := bumps (s := s-d) ⟨nn.trans l,(sub_le_self _ pos).trans hs.2⟩
    have ht := spots ⟨nn,k.trans hs.2⟩
    rw [sw.seq hb (spots hs) ht (u.up pos _) (u.down k)]
    exact sw.zero hb ht ((u.down k).trans (u.up pos _)) (u.gap win l)

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
