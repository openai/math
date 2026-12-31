module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Tint
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Perform
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Tensoring padded shows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Set BLine ArithmeticIntersections.Reel

/-- A bundle of estimates passed up a product, in per-unit-height terms.
The premium `r` governs tensor error bounds; `p` is the true coupon mass.
We retain equality of that mass to compare to external budgets at scan time.
Other fields add: lowering cushion `c`, error `e`, fee rebate `b`. -/
@[ext] structure Quote where
  r : ℝ
  p : ℝ
  c : ℝ
  e : ℝ
  b : ℝ

structure Quote.Good (q : Quote) : Prop where
  mass : 0 < q.p
  insured : q.p ≤ q.r
  cap : 0 ≤ q.c
  error : 0 ≤ q.e

lemma Quote.Good.pos {q : Quote} (h : q.Good) : 0 < q.r := h.mass.trans_le h.insured

def Quote.unit : Quote := ⟨1,1,0,0,0⟩

def Quote.times (q q' : Quote) : Quote :=
  ⟨q.r*q'.r,q.p*q'.p,q.c+q'.c,q.e+q'.e,q.b+q'.b⟩

lemma Quote.Good.times {q q' : Quote} (h : q.Good) (k : q'.Good) : (q.times q').Good :=
  ⟨mul_pos h.mass k.mass,mul_le_mul h.insured k.insured k.mass.le h.pos.le,
    add_nonneg h.cap k.cap,add_nonneg h.error k.error⟩

variable {P : Pool}

inductive Move (P : Pool) (t : ℝ) : P.X → P.X → Prop
  | tiny {x y} : P.tiny t x y → Move P t x y
  | path {z} : P.path z → t ∈ Icc 0 1 → Move P t (z 0) (z t)

lemma span_zero : (0:ℝ) ∈ span := by constructor <;> norm_num

lemma span_unit {t : ℝ} (ht : t ∈ Icc 0 1) : t ∈ span :=
  ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1, ht.2.trans (by norm_num)⟩

lemma Move.level {t x y} (h : Move P t x y) :
    P.active x ∧ P.active y ∧ P.H y = P.H x := by
  cases h with
  | tiny h => exact P.tiny_level h
  | path h k =>
    exact ⟨P.path_active h span_zero, P.path_active h (span_unit k), P.path_level h _ (span_unit k)⟩

lemma Move.nn {t x y} (h : Move P t x y) : 0 ≤ t := by
  cases h with
  | tiny h => exact (P.tiny_range h).1
  | path _ k => exact k.1

variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

def lowered (q : Quote) (f : P.X → ℝ) (u : P.X → Playbill (S A)) (x : P.X) :=
  (u x).lower (q.c * P.H x + f x)

/-- Show `u` relative to reference `o` (a function of height) with
correction `f`. -/
structure Cast (v : Season Ω S P) (w : ℝ) (q : Quote) (f : P.X → ℝ)
    (o : ℝ → S A) (target : ℝ → P.Token → Playbill (S A))
    (u : P.X → Playbill (S A)) : Prop extends q.Good where
  width : 0 < w
  correction {x} : P.active x → |f x| ≤ q.c * P.H x
  same {x y} : P.same x y → u y = u x
  thin {x} : P.active x → Thin (w * P.H x) q.r (o (P.H x)) (u x).display
  target_thin {x k} : P.admits x k →
    Thin (w * P.H x) q.r (o (P.H x)) (target (P.H x) k).display
  hit {x k} : P.admits x k →
    Close (w * P.H x) q.r (q.e * P.H x) (o (P.H x)) (lowered q f u x) (target (P.H x) k)
  move {t x y} : Move P t x y →
    Close (w * P.H x) q.r (q.e * (P.H x*t)) (o (P.H x)) (lowered q f u x) (lowered q f u y)
  performs {T x} : v.arc T x → T.Pass → ∀ z, pt z ∈ T.U →
    Performs T z (w * P.H (x z)) q.r (o (P.H (x z))) (fun i => u (x i))

variable {v : Season Ω S P} {w : ℝ} {q : Quote} {f : P.X → ℝ}
    {o : ℝ → S A} {F : ℝ → P.Token → Playbill (S A)}
    {u : P.X → Playbill (S A)}

lemma Cast.lower_thin (h : Cast v w q f o F u) {x} (hx : P.active x) :
    Thin (w * P.H x) q.r (o (P.H x)) (lowered q f u x).display :=
  (h.thin hx).lower (by linarith only [(abs_le.mp (h.correction hx)).1])

lemma Cast.lower_thin' (h : Cast v w q f o F u) {t x y} (hxy : Move P t x y) :
    Thin (w * P.H x) q.r (o (P.H x)) (lowered q f u y).display := by
  rw [← hxy.level.2.2]
  exact h.lower_thin hxy.level.2.1

lemma lowered_act (i : A.Iso B) (x) :
    lowered q f (fun y => (u y).act i) x = (lowered q f u x).act i := by
  unfold lowered Playbill.act Playbill.lower
  simp only [S.act_shift]

lemma Cast.act (h : Cast v w q f o F u) (i : A.Iso B) :
    Cast v w q f (fun t => S.act i (o t)) (fun t k => (F t k).act i)
      (fun x => (u x).act i) where
  toGood := h.toGood
  width := h.width
  correction := h.correction
  same e := by rw [h.same e]
  thin e := (h.thin e).act i
  target_thin e := (h.target_thin e).act i
  hit e := by rw [lowered_act]; exact (h.hit e).act i
  move e := by rw [lowered_act,lowered_act]; exact (h.move e).act i
  performs a t _ e := (h.performs a t _ e).act t i

variable {q' : Quote} {f' : P.X → ℝ} {u' : P.X → Playbill (S B)}

lemma lowered_mul (x) :
    lowered (q.times q') (f + f') (fun y => (u y).mul (u' y)) x =
      (lowered q f u x).mul (lowered q' f' u' x) := by
  simp only [lowered,Playbill.mul,Playbill.lower,S.shift_mul_shift,Quote.times,Pi.add_apply]
  ring_nf

lemma Cast.mul (c : S.Convolution) (h : Cast v w q f o F u)
    {o' F'} (k : Cast v w q' f' o' F' u') :
    Cast v w (q.times q') (f+f') (fun t => S.mul (o t) (o' t))
      (fun t i => (F t i).mul (F' t i)) (fun x => (u x).mul (u' x)) where
  toGood := h.toGood.times k.toGood
  width := h.width
  correction {x} e := by
    change |f x + f' x| ≤ (q.c+q'.c)*_
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (h.correction e) (k.correction e))
  same e := by rw [h.same e,k.same e]
  thin e := (h.thin e).mul c (k.thin e)
  target_thin e := (h.target_thin e).mul c (k.target_thin e)
  hit e := by
    rw [lowered_mul,show (q.times q').e = q.e+q'.e from rfl,add_mul]
    exact (h.hit e).mul c (k.hit e) (h.lower_thin ⟨_,e⟩) (h.target_thin e)
      (k.lower_thin ⟨_,e⟩) (k.target_thin e)
  move e := by
    rw [lowered_mul,lowered_mul,show (q.times q').e = q.e+q'.e from rfl,add_mul]
    exact (h.move e).mul c (k.move e) (h.lower_thin e.level.1) (h.lower_thin' e)
      (k.lower_thin e.level.1) (k.lower_thin' e)
  performs a t _ e := (h.performs a t _ e).mul t (k.performs a t _ e)
    (h.thin ((v.data a).active e)) (k.thin ((v.data a).active e))

lemma Cast.retarget (h : Cast v w q f o F u) {F' : ℝ → P.Token → Playbill (S A)}
    (tgt : ∀ x k, P.admits x k →
      Thin (w * P.H x) q.r (o (P.H x)) (F' (P.H x) k).display)
    (e : ∀ x k, P.admits x k →
      Close (w * P.H x) q.r 0 (o (P.H x)) (F (P.H x) k) (F' (P.H x) k)) :
    Cast v w q f o F' u :=
  { h with
    target_thin hx := tgt _ _ hx
    hit hx := by simpa using (h.hit hx).trans (e _ _ hx) }

lemma Quote.unit_good : Quote.unit.Good := ⟨one_pos,le_rfl,le_rfl,le_rfl⟩

lemma passive_cast (hw : 0 < w) (r : Pad S) :
    Cast v w Quote.unit 0 (r.point P)
      (fun t _ => poster (r.point P t)) (fun x => poster (r.point P (P.H x))) where
  toGood := Quote.unit_good
  width := hw
  correction _ := by simp [Quote.unit]
  same h := by rw [(P.same_level h).2.2]
  thin _ := Thin.refl ..
  target_thin _ := Thin.refl ..
  hit _ := by simpa [lowered,Quote.unit,Playbill.lower,poster] using Close.refl ..
  move e := by
    simp only [lowered,Playbill.lower,e.level.2.2,Pi.zero_apply,Quote.unit,zero_mul]
    exact Close.refl ..
  performs {T x} a t z _ :=
    let h := (v.data a).mark_level r.fill
    Performs.poster t ⟨h.reg, fun _ _ =>
      ⟨_, Filter.Eventually.of_forall fun _ => r.bounded.choose_spec P _⟩⟩ (h.signed _)

@[simp] lemma Quote.times_unit (q : Quote) : q.times .unit = q := by
  ext <;> simp [Quote.times,Quote.unit]

@[simp] lemma Quote.unit_times (q : Quote) : Quote.unit.times q = q := by
  ext <;> simp [Quote.times,Quote.unit]

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
