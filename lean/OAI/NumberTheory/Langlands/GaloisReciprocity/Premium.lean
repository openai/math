module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Pair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pay

/-!
# Paying the specialization premiums

The excess intersection gain bound (PF) on the arithmetic tape and on
each regular slot (dragging through the modular height-to-fee correction).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {s : Side} {D : SideDeck k b F s}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

variable {ι : Type*} [Fintype ι]

namespace Seat

variable {C : R.Bundle}

/-- Specialization excess paid at a station. -/
def premium (k : Seat R K) {C : R.Bundle} {w : ℝ}
    (p : Nat.Primes) (t : ℝ) (x y : k.Ecut C w) : ℝ :=
  rk (k.sp C w p (-t) 0 x ⊓ k.sp C w p (-t) 0 y) - rk (k.sp C w p (-t) 0 (x ⊓ y))

theorem Station.premium_nonneg {p} (st : k.Station p) (t : ℝ) (x y : k.Ecut C w) :
    0 ≤ k.premium p t x y := by
  have mono := st.sp_mono C w (-t) 0
  exact sub_nonneg.mpr (rk_mono (le_inf (mono inf_le_left) (mono inf_le_right)))

theorem Valid.pays (h : k.Valid)
    (p : ι → Nat.Primes) (hp : ∀ i, p i ∈ k.m.retained) (inj : Function.Injective p)
    (t : ℝ) (x y : k.Ecut C w) (e : ι → ℝ) (he : ∀ i, e i ≤ k.premium (p i) t x y) :
    k.ht C w (x ⊔ y) + k.ht C w (x ⊓ y) + ↑(∑ i, e i : ℝ) ≤
      k.ht C w x + k.ht C w y := by
  have : ∀ i, (k.P.spec (p i)).Good := fun i => (h.station (hp i)).spec
  have hc : Pairwise fun i j => (k.P.place (p i)).Coprime (k.P.place (p j)) :=
    fun {i j} ne => h.phase.tape.places.coprime
      (h.phase.subset (hp i)) (h.phase.subset (hp j)) (inj.ne ne)
  refine (add_le_add le_rfl
    (EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun i _ => he i))).trans ?_
  exact Lens.pays_pair hc (fun i => k.P.spec (p i)) (fun _ => -t) (fun _ => 0) _ x y _ (fun _ => rfl)

theorem Valid.unpaid (h : k.Valid) (x y : k.Ecut C w) :
    k.ht C w (x ⊔ y) + k.ht C w (x ⊓ y) ≤ k.ht C w x + k.ht C w y := by
  simpa using h.pays (ι := Empty) Empty.elim (by simp) (by simp [Function.Injective])
    0 x y Empty.elim (by simp)

theorem ht_ne_floor (x : k.Ecut C w) : k.ht C w x ≠ ⊥ := by simp [ht]

theorem Valid.unlit (hk : k.Valid) (on : d.On X Y) (h : ¬d.Aims X Y) : d.area X Y = 0 :=
  by_contra fun ne => h (hk.aims on.valid on.left on.right ne)

end Seat

namespace SideDeck

/-- Also the height-fee correction is modular. -/
def correction (F : Surface K S) (s : Side) (w : ℝ) (x : (F.slot X).Cut A) : ℝ :=
  -(X.otherMass * F.len x) + w * s.flip.mass (F.occ x)

namespace Ready

variable (r : D.Ready)
include r

theorem corr_mod (x y : (F.slot X).Cut A) :
    correction F s w (x ⊔ y) + correction F s w (x ⊓ y) =
      correction F s w x + correction F s w y := by
  have eq : s.flip.mass (F.occ (x ⊓ y) + F.occ (x ⊔ y)) = s.flip.mass (F.occ x + F.occ y) :=
    s.flip.mass_congr (r.slot.occ_mod x y)
  rw [Side.mass_add, Side.mass_add] at eq
  unfold correction
  linear_combination w * eq - X.otherMass * (F.len_mod x y)

variable (reg : X.Regular) (hw : (s.form X.thick).mass < w)
include reg hw

theorem price (x : (F.slot X).Cut A) :
    k.ht (b.r.tile A) w (D.read x w) = (F.fee X).bill x + ↑(correction F s w x) := by
  rw [r.deck.ht_read reg hw, Surface.xi, correction, EReal.coe_add, EReal.coe_neg,
    ← add_assoc, ← sub_eq_add_neg]

theorem paid_iff (x : (F.slot X).Cut A) :
    k.ht (b.r.tile A) w (D.read x w) ≠ ⊤ ↔ (F.fee X).bill x ≠ ⊤ := by
  rw [r.price reg hw]
  exact EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

theorem bill_pays (p : ι → Nat.Primes) (hp : ∀ i, p i ∈ k.m.retained)
    (inj : Function.Injective p) (t : ℝ) (x y : (F.slot X).Cut A) (e : ι → ℝ)
    (he : ∀ i, e i ≤ k.premium (p i) t (D.read x w) (D.read y w)) :
    (F.fee X).bill (x ⊔ y) + (F.fee X).bill (x ⊓ y) + ↑(∑ i, e i : ℝ) ≤
      (F.fee X).bill x + (F.fee X).bill y := by
  have eq (u v : (F.slot X).Cut A) :
      k.ht (b.r.tile A) w (D.read u w) + k.ht (b.r.tile A) w (D.read v w) =
        (F.fee X).bill u + (F.fee X).bill v +
          ↑(correction F s w u + correction F s w v : ℝ) := by
    rw [r.price reg hw, r.price reg hw, EReal.coe_add, add_add_add_comm]
  have le := r.law.pays p hp inj t _ _ e he
  rw [← r.deck.read_sup_apply, ← r.deck.read_inf_apply, eq, eq, r.corr_mod x y,
    add_right_comm, (EReal.addLECancellable_coe _).add_le_add_iff_right] at le
  exact le

theorem bill_one {p} (hp : p ∈ k.m.retained)
    (t : ℝ) (x y : (F.slot X).Cut A) :
    (F.fee X).bill (x ⊔ y) + (F.fee X).bill (x ⊓ y) +
        ↑(rk (D.sp p w t x ⊓ D.sp p w t y) - rk (D.sp p w t (x ⊓ y)) : ℝ) ≤
      (F.fee X).bill x + (F.fee X).bill y := by
  have l := r.bill_pays reg hw (fun _ : Unit => p) (fun _ => hp)
    (fun _ _ _ => rfl) t x y (fun _ => k.premium p t (D.read x w) (D.read y w)) (fun _ => le_rfl)
  rw [Fintype.sum_unique, premium, ← r.deck.read_inf_apply] at l
  exact l

end Ready

theorem narrow_rank {L : Type*} [Lattice L] [Ranked L] {x y : L} (le : x ≤ y) (z : L) :
    rk (y ⊓ z) - rk (x ⊓ z) ≤ rk y - rk x := by
  linarith [rk_sup_add_rk_inf x z, rk_sup_add_rk_inf y z, rk_mono (sup_le_sup le (le_refl z))]

theorem Exposed.gain {D : LowDeck k b F} (e : D.Exposed) (hk : k.Valid) (hd : D.Good)
    (on : d.On X Y) (x y : (F.slot X).Cut A) :
    ∀ᶠ w in atTop, ∀ᶠ t in atTop,
      d.area X Y * (F.left d X Y).gain x y ≤
        k.premium d.p t (D.read x w) (D.read y w) := by
  by_cases g : d.Aims X Y
  swap
  · rw [hk.unlit on g, zero_mul]
    have st := hk.station (hk.retained on.valid.1)
    exact .of_forall fun _ => .of_forall fun _ => st.premium_nonneg ..
  refine (g.eventually_wide (k := k) (s := .low)).mono fun w hw => hw.mono fun t h => ?_
  obtain ⟨i⟩ := e.image h A
  rw [Beam.gain, mul_sub, ← i.rk_cut, ← i.rk_cut, i.cut_inf,
    i.cut_left, i.cut_left, i.cut_left, inf_inf_inf_comm, inf_idem, premium]
  unfold sp
  rw [hd.read_inf_apply]
  have mono := (hk.station (hk.retained on.valid.1)).sp_mono (b.r.tile A) w (-t) 0
  exact narrow_rank (le_inf (mono inf_le_left) (mono inf_le_right)) _

end SideDeck
end OAI.NumberTheory.Langlands.GaloisReciprocity
