module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Bill
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Residual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-!
# Receipt calculus

Infima and suprema preserve receipts (allow twice the sum of fees), and hence bills.
The specialization error term is paid in **absolute** units, essential in narrow local
windows.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open ArithmeticIntersections
open scoped Ac

/-- Boolean choice of lattice operation. -/
def mix {A : Type*} [Lattice A] (k : Bool) (x y : A) : A :=
  match k with
  | false => x ⊓ y
  | true => x ⊔ y

lemma mix_le {A : Type*} [Lattice A] {x y z : A} (k) (h : x ≤ z) (i : y ≤ z) : mix k x y ≤ z := by
  cases k
  · exact inf_le_left.trans h
  · exact sup_le h i

lemma rdist_mix_le {A : Type*} [Lattice A] [Ranked A] (k) (x y u v : A) :
    rdist (mix k x y) (mix k u v) ≤ rdist x u + rdist y v := by
  apply le_trans _ (rdist_sup_add_rdist_inf x y u v)
  cases k
  · exact le_add_of_nonneg_left (rdist_nonneg ..)
  · exact le_add_of_nonneg_right (rdist_nonneg ..)

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {U : Set Nat.Primes} {B : Box L} {w : ℝ} {p : Nat.Primes} {a b : ℝ}

section
variable {A : R.Bundle} {X Y : A.Cut} {x y : ℝ} (hx : Paid A X x) (hy : Paid A Y y)
    (hn : A.Neutral)
include hx hy hn

lemma paid_mix (k) : Paid A (mix k X Y) (x+y) := by
  obtain ⟨_,_,_,_,hc,hd,_⟩ := Paid.uncross hx hy hn
  cases k
  · exact hd.mono (by linarith)
  · exact hc.mono (by linarith)

lemma sp_mix (h : P.Valid) (p) (a b) (k) :
    rdist (mix k (P.sp p a b A X) (P.sp p a b A Y)) (P.sp p a b A (mix k X Y)) ≤ x+y := by
  obtain ⟨c,_,hc,ec,hX⟩ := hx.adjust hn
  obtain ⟨d,_,hd,ed,hY⟩ := hy.adjust hn
  have : ∀ p, (P.spec p).Good := fun p => h.spec (mem_univ _)
  have ex := Arith.sum_weight_mul_excess_le
    (fun _ _ => h.coprime (mem_univ _) (mem_univ _)) P.spec
    {p} (fun _ => a) (fun _ => b) hX hY
  have wt := h.weight (mem_univ p)
  rw [Finset.sum_singleton, wt, one_mul, ec, ed, EReal.toReal_coe, EReal.toReal_coe] at ex
  refine le_trans ?_ (ex.trans ?_)
  · unfold PrimePlaces.sp
    have m := (P.spec p).sp_mono a b A
    cases k <;> simp only [mix]
    · rw [rdist_comm, rdist_of_le (le_inf (m inf_le_left) (m inf_le_right)),
        Arith.Specialization.excess, Arith.Specialization.rk_sp, Arith.Place.len,
        wt, div_one, one_mul]
      exact le_rfl
    · rw [rdist_of_le (sup_le (m le_sup_left) (m le_sup_right)),
        Arith.Specialization.excess_eq, Arith.Specialization.rk_sp, Arith.Place.len,
        wt, div_one, one_mul]
      exact le_rfl
  · linarith [EReal.toReal_nonpos (hn.nonpos (X ⊔ Y)), EReal.toReal_nonpos (hn.nonpos (X ⊓ Y))]

end

lemma rk_sp (h : P.Valid) (p) (hab : a ≤ b) (A : R.Bundle) (X : A.Cut) :
    rk (P.sp p a b A X) = (b-a) * rk X := by
  have := h.spec (mem_univ p)
  rw [PrimePlaces.sp, Arith.Specialization.rk_sp, h.weight (mem_univ p),
    one_mul, Arith.width, max_eq_left (sub_nonneg.mpr hab)]

namespace Receipt

variable {g g' V V' : (t.T w).Cut} {l l' : Win t w p a b} {e e' x x' : ℝ}
    (hg : Receipt t w B p a b g l V e x)
include hg

lemma combine (hg' : Receipt t w B p a b g' l' V' e' x') (h : t.Valid) (hw : 0 ≤ w) (k) :
    Receipt t w B p a b (mix k g g') (mix k l l') (mix k V V') (e+e') (2*(x+x')) where
  inside := mix_le k hg.inside hg'.inside
  generic := (rdist_mix_le ..).trans (add_le_add hg.generic hg'.generic)
  paid := (paid_mix hg.paid hg'.paid (h.neutral hw) k).mono (by
    obtain ⟨_,_,_,_⟩ := hg.paid.adjust (h.neutral hw)
    obtain ⟨_,_,_,_⟩ := hg'.paid.adjust (h.neutral hw)
    linarith)
  wet := by
    have s := sp_mix hg.paid hg'.paid (h.neutral hw) h.places p a b k
    exact (rdist_triangle ..).trans ((add_le_add
      ((rdist_mix_le ..).trans (add_le_add hg.wet hg'.wet)) s).trans (by rw [mul_add (b-a)]; linarith))

lemma move (hb : rdist g' g ≤ e') (hl : rdist l' l ≤ (b-a) * e') :
    Receipt t w B p a b g' l' V (e'+e) x where
  inside := hg.inside
  paid := hg.paid
  generic := (rdist_triangle ..).trans (add_le_add hb hg.generic)
  wet := (rdist_triangle ..).trans ((add_le_add hl hg.wet).trans (by rw [mul_add, add_assoc]))

lemma discrepancy (h : t.Valid) (hab : a ≤ b) :
    rdist l (P.sp p a b (t.T w) g) ≤ (b-a) * (2 * e) + x := by
  have := h.places.spec (mem_univ p)
  have m := (P.spec p).rdist_sp_le a b (t.T w) V g
  rw [h.places.weight (mem_univ p), one_mul, Arith.width,
    max_eq_left (sub_nonneg.mpr hab), rdist_comm V] at m
  have m' := m.trans (mul_le_mul_of_nonneg_left hg.generic (sub_nonneg.mpr hab))
  exact (rdist_triangle ..).trans ((add_le_add hg.wet m').trans (by linarith))

end Receipt

abbrev Dry (t : ETape P L) := ∀ w, Box L → (t.T w).Cut
abbrev Wet (t : ETape P L) := ∀ w, Box L → ∀ p a b, Win t w p a b

namespace Bill

variable {g g' : Dry t} {l l' : Wet t}

lemma combine (hg : Bill t U g l) (hg' : Bill t U g' l') (h : t.Valid) (k) :
    Bill t U (fun w B => mix k (g w B) (g' w B)) (fun w B p a b =>
      mix k (l w B p a b) (l' w B p a b)) := by
  intro ε he
  obtain ⟨c,hc,hx⟩ := hg _ (half_pos he)
  obtain ⟨d,hd,hy⟩ := hg' _ (half_pos he)
  refine ⟨2*(c+d), by positivity, ?_⟩
  intro w B hb p hp a b hab
  obtain ⟨V,hV⟩ := hx hb hp hab
  obtain ⟨V',hV'⟩ := hy hb hp hab
  have := hV.combine hV' h (B.mass_pos.trans hb).le k
  rw [← add_mul, add_halves, ← add_mul, ← mul_assoc] at this
  exact ⟨_, this⟩

lemma closed (h : ∀ ε : ℝ, 0 < ε → ∃ g' l', Bill t U g' l' ∧
    ∀ {w} {B : Box L}, B.mass < w →
      rdist (g w B) (g' w B) ≤ ε * B.mass ∧
      ∀ {p a b}, p ∈ U → a < b →
        rdist (l w B p a b) (l' w B p a b) ≤ (b-a) * (ε * B.mass)) :
    Bill t U g l := by
  intro ε he
  obtain ⟨g',l',hz,herr⟩ := h _ (half_pos he)
  obtain ⟨c,hc,hx⟩ := hz _ (half_pos he)
  refine ⟨c,hc,?_⟩
  intro w B hb p hp a b hab
  obtain ⟨V,hV⟩ := hx hb hp hab
  have := hV.move (herr hb).1 ((herr hb).2 hp hab)
  rw [← add_mul, add_halves] at this
  exact ⟨_, this⟩

lemma discrepancy (hg : Bill t U g l) (h : t.Valid) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w} {B : Box L}, B.mass < w → ∀ {p a b}, p ∈ U → a < b →
      rdist (l w B p a b) (P.sp p a b (t.T w) (g w B))
        ≤ (b-a) * (ε * B.mass) + C * tariff w B := by
  obtain ⟨C,hC,hx⟩ := hg _ (half_pos he)
  refine ⟨C,hC,?_⟩
  intro w B hb p a b hp hab
  obtain ⟨V,hV⟩ := hx hb hp hab
  have := hV.discrepancy h hab.le
  rwa [← mul_assoc 2, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this

end Bill

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
