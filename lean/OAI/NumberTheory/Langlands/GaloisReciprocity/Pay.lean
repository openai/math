module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Loss
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RadixOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import Mathlib.Data.EReal.Operations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Arrow excess bound in height convention

Here fee means negative degree; no neutrality required.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Lens

open ArithmeticIntersections Arith OrderDual

variable {R : Arith} {A B : R.Bundle} {ι : Type*} {v : ι → Place R}

theorem pays (h : Pairwise fun i j => (v i).Coprime (v j))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (a b : ι → ℝ) (t : Finset ι)
    (f : Mor A.obj B.obj) (x : A.Cut) (y : B.Cut)
    (m : A.Cut) (n : B.Cut) (e : ι → ℝ)
    (hm : m = x ⊓ (A.map B f).pull y) (hn : n = (A.map B f).push x ⊔ y)
    (he : ∀ i, e i =
      rk ((s i).sp (a i) (b i) B n) -
      rk ((((v i).reduce (a i) (b i)).map f).push ((s i).sp (a i) (b i) A x) ⊔
        (s i).sp (a i) (b i) B y)) :
    - A.d m + - B.d n + (↑(∑ i ∈ t, e i) : EReal) ≤ - A.d x + - B.d y := by
  by_cases hx : A.Rational x
  swap
  · rw [Bundle.d_eq_bot.mpr hx, EReal.neg_bot, EReal.top_add_of_ne_bot (by simp)]
    exact le_top
  by_cases hy : B.Rational y
  swap
  · rw [Bundle.d_eq_bot.mpr hy, EReal.neg_bot, EReal.add_top_of_ne_bot (by simp)]
    exact le_top
  subst m n
  have k := sum_weight_mul_excessMap_le h s t a b f hx hy
  rw [Finset.sum_congr (g := e) rfl (fun i _ => by
    rw [he, (s i).excessMap_eq, mul_sub, Place.len, mul_div_cancel₀ _ (v i).weight_pos.ne',
      ← mul_assoc, ← (s i).deg_sp]
    rfl)] at k
  rw [(hx.inf (hy.pull A f)).d_eq, ((hx.push B f).sup hy).d_eq,
    hx.d_eq, hy.d_eq] at k ⊢
  simp only [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [EReal.toReal_coe] at k
  linarith

/-- Emitter statement for two cuts. -/
theorem pays_pair (h : Pairwise fun i j => (v i).Coprime (v j))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (a b : ι → ℝ) (t : Finset ι)
    (x y : A.Cutᵒᵈ) (e : ι → ℝ)
    (he : ∀ i, let sp := fun z : A.Cutᵒᵈ => toDual ((s i).sp (a i) (b i) A z.ofDual)
      e i = rk (sp x ⊓ sp y) - rk (sp (x ⊓ y))) :
    - A.d (x ⊔ y).ofDual + - A.d (x ⊓ y).ofDual + (↑(∑ i ∈ t, e i) : EReal) ≤
      - A.d x.ofDual + - A.d y.ofDual := by
  apply pays h s a b t (aid _)
  · rw [Bundle.map_aid, Mor.aid_pull, ofDual_sup]
  · rw [Bundle.map_aid, Mor.aid_push, ofDual_inf]
  · intro i
    rw [AF.map_aid, Mor.aid_push, he]
    dsimp only
    rw [← toDual_sup, rk_toDual, rk_toDual]
    abel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Lens

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Arith OrderDual

variable {R : Arith} {K : Sky} {S : Seat R K}
variable {C : R.Bundle} {F : Profile K.G} {u v : ℝ} {q : Nat.Primes}

theorem Generic.pays_loss (g : S.Generic) (hq : q ∈ S.t.uses)
    (hu : F.mass ≤ u) (h : u ≤ v) {X Y : S.Ink C}
    (bx : X v ≤ S.slot C v F) (yx : Y v ≤ X v) (hy : S.rad C q u v (Y v) = Y u)
    {ι : Type*} {p : ι → Nat.Primes}
    (hp : ∀ i, S.Station (p i))
    (hc : Pairwise fun i j => (S.P.place (p i)).Coprime (S.P.place (p j)))
    (a b : ι → ℝ) (t : Finset ι) :
    S.ht C u (S.rad C q u v (X v)) + S.ht C v (Y v) +
      (↑(∑ i ∈ t, S.loss C (p i) q X Y u v (a i) (b i)) : EReal) ≤
      S.ht C u (Y u) + S.ht C v (X v) := by
  have : ∀ i, (S.P.spec (p i)).Good := fun i => (hp i).spec
  unfold ht
  apply Lens.pays hc (fun i => S.P.spec (p i)) a b t (S.radix C q u v)
  · rw [map_radix, ← hy, rad, rad, ofDual_toDual, ofDual_toDual,
      inf_eq_right.mpr ((S.radixG ..).pull_mono (show (X v).ofDual ≤ (Y v).ofDual from yx))]
  · rw [map_radix]
    apply toDual.injective
    rw [toDual_ofDual, toDual_sup, toDual_ofDual]
    refine (g.rad_eq_rad hq hu h (yx.trans bx) (inf_le_right.trans bx)).mp ?_
    rw [hy, rad, ofDual_inf, ofDual_toDual, Mor.pull_sup_push, toDual_sup,
      toDual_ofDual, eq_comm, inf_eq_left, ← hy]
    exact S.rad_mono C q u v yx
  · intro i
    rw [Station.loss_eq, sp, radBack, sp, sp, ofDual_toDual, ← toDual_sup,
      sup_comm, rk_toDual, rk_toDual, sub_sub_sub_cancel_left]

theorem Generic.pays_one (g : S.Generic) (hq : q ∈ S.t.uses)
    (hu : F.mass ≤ u) (h : u ≤ v) {X Y : S.Ink C}
    (bx : X v ≤ S.slot C v F) (yx : Y v ≤ X v) (hy : S.rad C q u v (Y v) = Y u)
    {p : Nat.Primes} (hp : S.Station p) (a b) :
    S.ht C u (S.rad C q u v (X v)) + S.ht C v (Y v) +
      (↑(S.loss C p q X Y u v a b) : EReal) ≤
      S.ht C u (Y u) + S.ht C v (X v) := by
  simpa only [Finset.sum_singleton] using g.pays_loss hq hu h bx yx hy
    (p := fun _ : Unit => p) (fun _ => hp) (by intro i j n; exact (n rfl).elim)
    (fun _ => a) (fun _ => b) {()}

theorem ht_bot (S : Seat R K) (C : R.Bundle) (w) :
    S.ht C w ⊥ = ↑(-(S.ET C w).deg : ℝ) := by
  rw [ht, ofDual_bot, Bundle.d_top, EReal.coe_neg]

@[expose] def Priced (S : Seat R K) (C : R.Bundle) (F : Profile K.G) : Prop :=
  ∃ k : ℝ, ∀ w, F.mass < w →
    S.ht C w (S.slot C w F) = S.ht C w ⊥ + ↑(k + w * (F.moment*C.rank) : ℝ)

namespace Priced
variable (f : S.Priced C F) (g : S.Generic) (hq : q ∈ S.t.uses)
    (hu : F.mass < u) (h : u ≤ v)
include f g hq hu h

theorem pays_many {ι : Type*} {p : ι → Nat.Primes} (hp : ∀ i, S.Station (p i))
    (hc : Pairwise fun i j => (S.P.place (p i)).Coprime (S.P.place (p j)))
    (a b : ι → ℝ) (t : Finset ι) :
    ∑ i ∈ t, S.toll C F (p i) q u v (a i) (b i) ≤ (v-u)*(F.moment*C.rank) := by
  obtain ⟨k,f⟩ := f
  have z := g.pays_loss hq hu.le h (X := fun w => S.slot C w F) (Y := fun _ => ⊥)
    le_rfl bot_le (S.rad_bot ..) hp hc a b t
  rw [g.rad_slot C hq (F.mass_nonneg.trans hu.le) h, f u hu, f v (hu.trans_le h),
    ht_bot, ht_bot] at z
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at z
  unfold toll
  linear_combination z

theorem pays_single {p} (hp : S.Station p) (a b) :
    S.toll C F p q u v a b ≤ (v-u)*(F.moment*C.rank) := by
  simpa only [Finset.sum_singleton] using f.pays_many g hq hu h
    (p := fun _ : Unit => p) (fun _ => hp) (by intro i j n; exact (n rfl).elim)
    (fun _ => a) (fun _ => b) {()}

theorem pays_pair {p r} (hp : S.Station p) (hr : S.Station r)
    (hc : (S.P.place p).Coprime (S.P.place r)) (a b c d) :
    S.toll C F p q u v a b + S.toll C F r q u v c d ≤ (v-u)*(F.moment*C.rank) := by
  simpa using f.pays_many g hq hu h (p := fun i : Bool => if i then r else p)
    (by rintro (_|_); exact hp; exact hr)
    (by
      rintro (_|_) (_|_) ne
      · exact (ne rfl).elim
      · exact hc
      · exact hc.symm
      · exact (ne rfl).elim)
    (fun i => if i then c else a) (fun i => if i then d else b) {false, true}

end Priced

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
