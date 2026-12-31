module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Wire.Imitate

/-!
# Coupling circle to word

For winding tags. Add an independent circle pad; the marker plus pad
is relabeled by two shears. The circle thus produced tracks the real reading
of the word, so that wound row/column readings are mutually predictable with
our marker readings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Filter _root_.NumberField Focus
variable {I : Type} {U : UFrame I} {X : I → Type}

variable {E : Type} [Field E] [NumberField E]

namespace Kick
variable {θ : Dial E} {d n : ℕ} {G : ℕ+} (k : Kick θ d n G)

def imprint (t : ZMod G) : θ.Word n :=
  θ.mark n (θ.int (k.Q 0 (t.val / k.W)))

def pad (z : θ.Word n) (t : ZMod G) : ZMod G :=
  t + ⌊k.W * k.val (z - k.imprint t)⌋

def stir : Equiv.Perm (θ.Word n × ZMod G) where
  toFun x := (x.1 - k.imprint x.2, k.pad x.1 x.2)
  invFun y :=
    let t : ZMod G := y.2 - ⌊k.W * k.val y.1⌋
    (y.1 + k.imprint t, t)
  left_inv x := by simp [pad]
  right_inv y := by simp [pad]

end Kick
namespace Wire

open Analysis.Langlands

variable {θ : Dial E} {d : ℕ} {n : I → ℕ} {G : I → ℕ+}
  {r : Wire θ d n G U}

variable (r)

def imprint (f : ∀ i, X i → θ.Word (n i)) (t : ∀ i, X i → ZMod (G i)) (i : I) (x : X i) :=
  (r.k i).pad (f i x) (t i x)

def circle (_ : Wire θ d n G U) (z : Couple X) (t : ∀ i, X i → ZMod (G i)) :=
  delta U z fun i x => ((t i x).val : ℝ)

lemma circle_coarse (t : ∀ i, X i → ZMod (G i)) :
    ∀ᶠ z in r.c.same X, r.Coarse (r.circle z t) := by
  apply coarse
  intro x
  apply moderate_one.mono
  apply leO_of_abs_le
  unfold size; ultra with i
  rw [abs_one, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast (t i (x i)).val_lt.le

lemma circle_read (z : Couple X) (t : ∀ i, X i → ZMod (G i)) :
    r.c.read G (delta U z t) (r.circle z t) :=
  r.c.readVal ..

variable {r}

lemma Broad.circle (h : r.Broad) (f : ∀ i, X i → θ.Word (n i))
    (t : ∀ i, X i → ZMod (G i)) :
    ∀ᶠ z in r.c.same X,
      Negligible r.K (r.circle z (r.imprint f t) - r.W * r.signal z f) := by
  let p := r.imprint f t
  let g i x := (r.k i).imprint (t i x)
  let a i x := f i x - g i x
  filter_upwards [r.circle_coarse t, r.circle_coarse p,
    h.signal_coarse f, h.signal_coarse a,
    h.round (fun _ => 0) (fun i x => (t i x).val / (r.k i).W),
    r.c.readFloor G (fun i x => (r.k i).W * (r.k i).val (a i x))]
    with z ct cp cf ca dg q
  have imprint : r.radio.Decode (delta U z g) (r.circle z t / r.W) := by

    unfold g Kick.imprint
    convert dg using 1
    unfold Wire.circle W delta; ultra with i; rw [sub_div]
  have rel : Negligible r.K (r.circle z t / r.W + r.signal z a - r.signal z f) := by
    apply h.tiny _ (((ct.div h.inv).add ca).sub cf)
    convert (imprint.add (h.report z a)).sub (h.report z f) using 1
    unfold delta a; ultra with i; abel
  have pad : r.c.read G (delta U z p) (r.circle z t + r.W * r.signal z a) := by
    convert (r.circle_read z t).add q using 1
    · unfold delta p a Wire.imprint Kick.pad g
      ultra with i; abel
    · unfold W signal delta; ultra with i; rw [mul_sub]
  have tiny : Negligible r.K (r.circle z p - (r.circle z t + r.W * r.signal z a)) := by
    apply Focus.read.negligible _ (cp.sub (ct.add (ca.smul h.wave)))
    simpa using (r.circle_read z p).sub pad
  convert tiny.add (h.wave.mul_negligible rel) using 1
  rw [mul_sub,mul_add,mul_div_cancel₀ _ h.Wpos.ne']
  abel

private lemma Broad.both (h : r.Broad) {d : r.radio.Word}
    {e : U.Germ (fun i => ZMod (G i))} {x}
    (dx : r.radio.Decode d x) (ex : r.c.read G e (r.W * x)) (cx : r.Coarse x) :
    d = 0 ↔ e = 0 := by
  constructor
  · intro hd
    rw [hd] at dx
    exact ex.eq_zero (h.wave.mul_negligible (h.tiny dx cx))
  · intro he
    rw [he] at ex
    have tiny := h.inv.mul_negligible (ex.negligible (cx.smul h.wave))
    rw [inv_mul_cancel_left₀ h.Wpos.ne'] at tiny
    exact dx.eq_zero tiny

variable (f : ∀ i, X i → θ.Word (n i)) (t : ∀ i, X i → ZMod (G i))

lemma Broad.woundRow (h : r.Broad) {α : Point d I} (a : r.Bounded α)
    (y : ∀ i, X i → Grid d (G i)) :
    ∀ᶠ z in r.c.same X,
      (delta U z (fun i x => f i x + (r.k i).row (α i) (y i x)) = 0 ↔
       delta U z (fun i x => r.imprint f t i x + (⌊α i ⬝ᵥ digits (y i x)⌋ : ZMod (G i))) = 0) := by
  let p := r.imprint f t
  filter_upwards [h.signal_coarse f, h.circle f t, r.grid_coarse y,
    h.row α y, r.c.readFloor G (fun i x => α i ⬝ᵥ digits (y i x))]
    with z cf eq cy dy q

  apply h.both (x := r.signal z f + (r.vec α ⬝ᵥ r.grid z y) / r.W)
  · convert (h.report z f).add dy using 1
    unfold delta; ultra with i; abel
  · rw [mul_add, mul_div_cancel₀ _ h.Wpos.ne']
    convert ((r.circle_read z p).alter eq).add q using 1
    · unfold delta p; ultra with i; abel
    · unfold dotProduct vec grid delta; ultra with i
      simp [mul_sub,Finset.sum_sub_distrib]
  · exact cf.add ((coarse_sum _ (fun j _ => (cy j).smul (a j))).div h.inv)

lemma Broad.woundCol (h : r.Broad) {β : Point d I} (b : r.Bounded β) :
    ∀ᶠ z in r.c.same X,
      delta U z (fun i x => (r.k i).col (β i) (f i x) -
        (fun l => (⌊(r.imprint f t i x).val * β i l⌋ : ZMod (G i)))) = 0 := by
  let p := r.imprint f t
  filter_upwards [h.circle f t, r.col β f, eventually_all.mpr (fun l =>
    r.c.readFloor G (fun i x => (p i x).val * β i l))]
    with z eq df q
  apply vector_zero
  intro j
  apply Focus.read.eq_zero _
    (show Negligible r.K (r.W * r.signal z f * r.vec β j - r.circle z p * r.vec β j)
      by rw [← sub_mul, ← neg_sub]; exact eq.neg.mul_moderate (b _))
  convert (df j).sub (q j) using 1
  · unfold delta p; ultra with i; simp only [Pi.sub_apply]; abel
  · unfold Wire.circle delta vec; ultra with i; rw [sub_mul]

end Wire
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
