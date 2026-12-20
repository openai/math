module
public import OAI.NumberTheory.ShaFiniteness.Jets.Paid
public import OAI.NumberTheory.ShaFiniteness.Jets.Reparam
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy

/-!
## Heights and shape of auxiliary matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Classical Filter

variable {E : Geo} {K : Amb} {d j k : ℕ}

namespace Stamp

structure Label (x : Stamp E) (K : Amb) (n : ℕ) (p : Prop) (z : ℂ) : Prop where
  paid : x.Paid n z
  mem : z ∈ K
  shape : z ≠ 0 → p

namespace Label
variable {x : Stamp E} {n m : ℕ} {p q r : Prop} {z z' : ℂ}

lemma zero : x.Label K n p 0 := ⟨paid_zero,zero_mem _,fun h => (h rfl).elim⟩

lemma mul (h : x.Label K n p z) (h' : x.Label K m q z') (hr : p → q → r) :
    x.Label K (n+m) r (z*z') :=
  ⟨h.paid.mul h'.paid,mul_mem h.mem h'.mem,
    fun ne => hr (h.shape (left_ne_zero_of_mul ne)) (h'.shape (right_ne_zero_of_mul ne))⟩

lemma raise [NeZero m] (h : x.Label K n p z) (hle : n ≤ m*k) :
    (x.boost m).Label K k p z :=
  ⟨h.paid.raise hle,h.mem,h.shape⟩

lemma sum {f : Fin k → ℂ} (h : ∀ i, x.Label K n p (f i)) :
    x.Label K (k+n) p (∑ i, f i) := by
  refine ⟨paid_sum (fun i => (h i).paid), sum_mem (fun i _ => (h i).mem), fun ne => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact (h i).shape hi

lemma scale (h : x.Label K n p z) (hc : z' ∈ K) (hx : x.w.v z' ≤ x.M) (j : ℕ) :
    x.Label K (j+n) p (z'^j * z) :=
  mul (p := True) ⟨paid_pow hx j,pow_mem hc _,fun _ => trivial⟩ h fun _ => id

end Label
end Stamp
open Stamp

structure Margin {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ι → Prop) (b : ℝ)
    (B : Matrix ι ι K) : Prop where
  tag : Tag B b
  unit : IsUnit B
  shape : ∀ x y, B x y ≠ 0 → r x y

instance : (postage E).NeBot := by
  apply Filter.NeBot.mk
  intro h
  obtain ⟨f,-,k,hf⟩ := Postage.extract
    (show ∀ᶠ _ in postage E, False by rw [h]; simp)
  exact hf ⟨.inf (RingEquiv.refl _), _, k _⟩ le_rfl

lemma Postage.margin (K : Amb) {p : Stamp E → Prop} (h : ∀ᶠ x in postage E, p x) :
    ∃ c : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ},
      IsUnit B → ∀ {n : ℕ} {r : ι → ι → Prop},
        (∀ x, p x → ∀ i j, x.Label K n (r i j) (B i j)) →
        ∃ A : Matrix ι ι K, Copy A B ∧ Margin r (n*c) A := by
  obtain ⟨c,-,t⟩ := Postage.tag (K := K) h
  obtain ⟨x,hx⟩ := h.exists
  refine ⟨c, ?_⟩
  intro ι _ _ B hu n r hr
  have hc := copy_of_mem (fun i j => (hr x hx i j).mem)
  refine ⟨_,hc,t _ _ ?_, hc.unit hu, ?_⟩
  · intro y hy i j
    rw [hc i j]
    exact (hr y hy i j).paid
  · intro i j ne
    exact (hr x hx i j).shape fun e => ne (Subtype.ext ((hc i j).trans e))

def edge (i v : (Coord d j × Fin k)) : Prop :=
  i.1.1 = v.1.1 ∧ i.2 ≤ v.2

lemma edge.trans {i y v : (Coord d j × Fin k)} (h : edge i y) (h' : edge y v) :
    edge i v := ⟨h.1.trans h'.1,h.2.trans h'.2⟩

variable [NeZero d] {P : Pt}

structure GridFunds (x : Stamp E) (K : Amb) (d : ℕ) (P : Pt) (f : FF E) : Prop where
  point : P ∈ Defined E K
  based (t : Grid d) : (shift t.val f).Based K
  holds (t : Grid d) : (x.disk P).Holds (shift t.val f) x.M

namespace GridFunds

lemma eventual [NumberField K] (hp : P ∈ Defined E K) (hd : grid d ≤ Defined E K)
    {f : FF E} (hf : f.Based K) (hu : UnitGrid d P f) :
    ∀ᶠ x in postage E, GridFunds x K d P f := by
  have b (t : Grid d) := hf.shift (hd t.property)
  have h : ∀ᶠ x in postage E, ∀ t : Grid d, (x.disk P).Holds (shift t.val f) x.M :=
    eventually_all.mpr fun t => Postage.unit (b t) hp ((jump_shift ..).mpr (hu t))
  exact h.mono fun _ hx => ⟨hp,b,hx⟩

variable {x : Stamp E} {f : FF E} (h : GridFunds x K d P f)
include h

lemma here (n : ℕ) (i v : Coord d j) :
    x.Label K (46*j) (i.1=v.1) ((Read.here E P).mult d j (f ^ (j/n)) i v) := by
  rw [Read.mult_apply]
  split
  next he =>
    rw [Read.obs, Read.move_here, map_pow]
    refine ⟨?_, ((Chart.based_std h.point).jet j).get ((h.based _).pow _) _, fun _ => he.1⟩
    apply (((h.holds _).pow _).taylor x.tiny _).trans
    rw [Stamp.radius]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by mist only)
      (show _ ≤ x.M ^ 45 by mist only) _) (pow_nonneg x.pos.le _))
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ x.one (by have := Nat.div_le_self j n; omega)
  exact Label.zero

lemma path (n : ℕ) {a : Option (Arc E K)} (ha : x.Funded a) (i v : Coord d j × Fin k) :
    x.Label K (47*j+96*k) (edge i v)
      (flat ((along P a k).mult d j (f ^ (j/n))) i v) := by
  rw [flat_coeff]
  split
  next hv =>
    rw [Read.mult_apply]
    split
    next he =>
      rw [Read.obs,map_pow]
      exact ⟨(ha.move ((h.holds _).pow _) _ _).inc (by have := Nat.div_le_self j n; omega),
        (based_along h.point a k).move ((h.based _).pow _) _ _, fun _ => ⟨he.1,hv⟩⟩
    rw [map_zero]; exact Label.zero
  exact Label.zero

end GridFunds

namespace Jet

lemma rows_label {S : Jet k ℂ →ₐ[ℂ] Jet k ℂ} {x : Stamp E} {n}
    (hS : ∀ i v : Fin k, x.Paid n (cf i (S (ind ^ v.val))))
    (hb : ∀ v, (S (ind ^ v)).Based K) (i v : Coord d j × Fin k) :
    x.Label K n (edge i v) (rows S.toLinearMap i v) := by
  rcases lt_or_ge v.2 i.2 with hl|hl
  · rw [rows_upper _ _ _ hl]; exact Label.zero
  rw [rows_apply]
  split
  next he => exact ⟨hS _ _,hb _ _,fun _ => ⟨congrArg Prod.fst he,hl⟩⟩
  exact Label.zero

lemma label_mul_rows {x : Stamp E} {n m : ℕ} {S : Module.End ℂ (Jet k ℂ)}
    {B : Matrix (Coord d j × Fin k) (Coord d j × Fin k) ℂ}
    (hb : ∀ i v, x.Label K n (edge i v) (B i v))
    (hs : ∀ i v : Coord d j × Fin k, x.Label K m (edge i v) (rows S i v))
    (i v : Coord d j × Fin k) :
    x.Label K (k+(n+m)) (edge i v) ((B * rows (ι := Coord d j) S) i v) ∧
    x.Label K (k+(m+n)) (edge i v) ((rows (ι := Coord d j) S * B) i v) := by
  rw [rows,mul_separate,separate_mul]
  constructor <;> apply Label.sum <;> intro r
  · specialize hs (v.1,r) v
    rw [rows,separate_apply,ite_eq_left rfl] at hs
    exact (hb _ _).mul hs edge.trans
  · specialize hs i (i.1,r)
    rw [rows,separate_apply,ite_eq_left rfl] at hs
    exact hs.mul (hb _ _) edge.trans

end Jet
end OAI.NumberTheory.ShaFiniteness.Jets
