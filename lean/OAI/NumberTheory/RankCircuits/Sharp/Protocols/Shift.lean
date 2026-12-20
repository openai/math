module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Cashbox

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

variable [Laws P]

theorem H_determine (x : Desk P α) (X : α → A) {R : α → B} (gone : x.Vanish R)
    (recover : ∀ a b, X a = X b → R a = R b → a = b) :
    x.H X = x.e := by
  have inj : Function.Injective (fun a => (X a, R a)) :=
    fun _ _ h => recover _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2
  refine le_antisymm (x.H_le_e X) ?_
  rw [←x.H_inj inj]
  calc
    _ ≤ x.H X + x.H R := x.ctx.ent_pair_le X R
    _ = _ := by rw [gone.H_zero,add_zero]

namespace Sealed

variable [IsGalois ℚ K] [Spectrum.WAPI] [Harvest P]
variable {ι : K →+* F} {b : Band} {m n : ℕ} {w v : ℝ}

/-- One downshift of a batched input. -/
private theorem move {k : ℕ} [NeZero k] [Fintype N] [Nonempty N]
    {x : Batch.On P K (N × Fin k)}
    (h : Sealed ι b m w x.batch) (big : 4 * HR.rad K ≤ exp w)
    (p : 2 ≤ n) (size : exp w / (n-1) + 2 * HR.rad K ≤ exp v) :
    ∃ y : Batch P K, Sealed ι b m v y ∧ y.excess b m ≤ x.batch.excess b m ∧
      x.batch.e ≤ y.e + dimℚ K * (log n + (w+1)/k) := by
  let f (i : N) a j := x.signal a (i,j)
  let R a i := Cashbox.roll n (f i a) k
  let Y a (ij : N × Fin k) := Cashbox.digit n (f ij.1 a) ij.2

  have width i a j : Encoder.Cube w (f i a j) := h.cubic _ _
  have tagged i : Mark ι b m x.desk (f i) := fun j => h.marked (i,j)
  have mR : Mark ι b m x.desk R := fun i => Cashbox.tag_roll (tagged i) n k
  have cR : Cubic (w + k * log n) R := fun a i => Cashbox.last p (width i a)
  let r := x.desk.reveal R
  have income : r.k.H Y = x.desk.e - x.desk.H R := by
    rw [←r.kernel.e]
    apply H_determine _ _ r.kernel.vanish
    intro a b ab cd
    apply x.inj
    funext ⟨i,j⟩
    exact congrFun (Cashbox.decode (f := f i a) (g := f i b) (congrFun cd i)
      (fun l => congrFun ab (i,l))) j
  have mY : Mark ι b m r.k Y := fun ⟨i,j⟩ =>
    Cashbox.tag_digit ((tagged i).holds r.holds)
      (r.kernel.vanish.comp (fun z => z i)) j
  have cY : Cubic v Y := fun _ _ => Cashbox.smaller p (width _ _) size _
  obtain ⟨y,yok,e,c⟩ := mY.image cY
  rw [income] at e
  refine ⟨y,yok,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (lane_pos (N × Fin k))
    rw [lanes_excess,Batch.excess,mul_sub,mul_left_comm (lanes (N × Fin k)) (_ / _),e]
    cash only [mR.harvest r,r.kernel.ht',c]

  · apply le_of_mul_le_mul_left _ (lane_pos (N × Fin k))
    rw [lanes_e,mul_add,e,sub_add_eq_add_sub,le_sub_iff_add_le,add_le_add_iff_left,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_assoc,mul_left_comm (k : ℝ)]
    have hw : 4 * HR.rad K ≤ exp (w + k * log n) := by lcash only [big,p]
    refine (cR.cap x.desk hw).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
    lcash only [hw,NeZero.pos k]

omit [Laws P] [IsGalois ℚ K] [Spectrum.WAPI] [Harvest P] in
private theorem radix (big : 4 * HR.rad K ≤ exp v) :
    ∃ n : ℕ, 2 ≤ n ∧ exp w / (n-1) + 2 * HR.rad K ≤ exp v ∧
      log n ≤ w-v + (4 * HR.rad K / exp v + 2 * exp (v-w)) := by
  let t := exp w / (exp v - 2 * HR.rad K)
  let n := ⌈t⌉₊+1
  have lo : t ≤ n-1 := by cash only [Nat.le_ceil t] unfold [n]
  have hi : (n:ℝ) ≤ t+2 := by
    have p : 0 ≤ t := by lcash unfold [t]
    cash only [Nat.ceil_lt_add_one p] unfold [n]
  have p : 2 ≤ n := by lcash only [big,lo] unfold [t]
  refine ⟨n,p,by lcash only [big,p,lo] unfold [t],?_⟩
  have q : t / exp (w-v) ≤ 1 + 4 * HR.rad K / exp v := by
    unfold t
    rw [exp_sub]
    have s : 0 < exp v - 2 * HR.rad K := by cash only [big]
    field_simp
    cash only [big]
  have r : (n:ℝ) / exp (w-v) ≤
      (1 + 4 * HR.rad K / exp v) + 2 * exp (v-w) := by
    apply (div_le_div_of_nonneg_right hi (exp_pos _).le).trans
    rw [add_div]
    exact add_le_add q (by lcash only)
  lcash only [r,p]

/-- Descend to any large cube by finite radix exchange. -/
theorem descend {x : Batch P K} (h : Sealed ι b m w x)
    (le : v ≤ w) (big : 4 * HR.rad K ≤ exp v) :
    ∃ y : Batch P K, Sealed ι b m v y ∧ y.excess b m ≤ x.excess b m ∧
      x.e ≤ y.e + dimℚ K * (w-v + (4 * HR.rad K / exp v + 3 * exp (v-w))) := by
  obtain ⟨n,p,size,cost⟩ := radix (w := w) big
  obtain ⟨k,kbig⟩ := exists_nat_gt ((w+1)/exp (v-w))
  have wp : 0 < w := by lcash only [le,big]
  have : NeZero k := ⟨by lcash only [kbig,wp]⟩
  have copy := x.copy_spread (Equiv.refl (x.I × Fin k))
  obtain ⟨y,yok,c,e⟩ := move (h.copy copy) (by lcash only [le,big]) p size
  refine ⟨y,yok,c.trans (copy_excess copy),?_⟩
  rw [←copy.e]
  apply e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity)))
  have l : (w+1)/k ≤ exp (v-w) := by lcash only [kbig,wp]
  cash only [cost,l]

end Sealed

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
