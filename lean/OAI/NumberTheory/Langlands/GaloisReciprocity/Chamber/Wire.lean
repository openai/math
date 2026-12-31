module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Derivative

/-!
# Signal wire

Two frequency ranges. In both there is an arithmetic linear reading
of rows. At broad range also both grid and word variation is coarse-small.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Filter _root_.NumberField Focus
variable {I : Type} {U : UFrame I} {X : I → Type}

variable {E : Type} [Field E] [NumberField E]

structure Wire (θ : Dial E) (d : ℕ) (n : I → ℕ) (G : I → ℕ+) (U : UFrame I) where
  k : ∀ i, Kick θ d (n i) (G i)
  c : Focus U

namespace Wire

open Analysis.Langlands

variable {θ : Dial E} {d : ℕ} {n : I → ℕ} {G : I → ℕ+}
  (r : Wire θ d n G U)

abbrev radio : Radiogram E U := ⟨θ, r.c.K, n⟩
abbrev K := r.c.K
def W := U.cls fun i => (r.k i).W
abbrev N := r.radio.N
def size (_ : Wire θ d n G U) := U.cls fun i => (G i : ℝ)

structure Sharp : Prop where
  inv : Moderate r.K (r.W⁻¹)
  Wpos : 0 < r.W
  costs : ∃ C H B δ ε : I → ℝ, Moderate r.K (U.cls C) ∧ Moderate r.K (U.cls B) ∧
    ∀ᶠ i in U.f, (r.k i).Sound (C i) (H i) (B i) (δ i) (ε i)

structure Broad : Prop extends Sharp r where
  wave : Moderate r.K r.W
  balance : Moderate r.K (r.size / r.N)
  reverse : Moderate r.K (r.N / r.size)
  bounded : ∀ z : ∀ i, θ.Word (n i),
    Moderate r.K ((U.cls fun i => (r.k i).val (z i)) / r.size)

abbrev Point (d : ℕ) (I : Type) := I → Fin d → ℝ


def vec (_ : Wire θ d n G U) (α : Point d I) (j : Fin d) := U.cls fun i => α i j

def signal (z : Couple X) (f : ∀ i, X i → θ.Word (n i)) :=
  delta U z fun i x => (r.k i).val (f i x)

def grid (_ : Wire θ d n G U) (z : Couple X) (y : ∀ i, X i → Grid d (G i)) (j : Fin d) :=
  delta U z fun i x => digits (y i x) j

/-- Coarse: tiny when divided by size. Fine: tiny even after multiplying by size. -/
def Coarse (x : U.H ℝ) := Negligible r.K (x / r.size)
def Fine (x : U.H ℝ) := Negligible r.K (x * r.size)

lemma size_ge : 1 ≤ r.size := by unfold size; ultra with i; exact_mod_cast (G i).pos
lemma pos : 0 < r.size := zero_lt_one.trans_le r.size_ge

lemma fine_zero : r.Fine 0 := by simp [Fine]
lemma coarse_zero : r.Coarse 0 := by simp [Coarse]

variable {r} {s t : U.H ℝ}

lemma Fine.tiny (h : r.Fine s) : Negligible r.K s :=
  h.mono <| leO_of_abs_le (by
    rw [abs_mul, abs_of_pos r.pos]
    exact le_mul_of_one_le_right (abs_nonneg _) r.size_ge)

lemma Coarse.add (h : r.Coarse s) (k : r.Coarse t) : r.Coarse (s+t) := by
  rw [Coarse, add_div]
  exact Negligible.add h k

lemma Coarse.sub (h : r.Coarse s) (k : r.Coarse t) : r.Coarse (s-t) := by
  rw [Coarse, sub_div]
  exact Negligible.sub h k

lemma Coarse.smul (h : r.Coarse s) (k : Moderate r.K t) : r.Coarse (t*s) := by
  rw [Coarse, mul_div_assoc]; exact k.mul_negligible h

lemma Coarse.times (h : r.Coarse s) (k : Moderate r.K t) : r.Coarse (s*t) := by
  rw [mul_comm]; exact h.smul k

lemma Coarse.div (h : r.Coarse s) (k : Moderate r.K (t⁻¹)) : r.Coarse (s/t) := by
  rw [div_eq_mul_inv]; exact h.times k

lemma Fine.coarse (h : r.Fine t) (k : r.Coarse s) : Negligible r.K (t*s) := by
  have e : t*s = t*r.size * (s / r.size) := by field_simp [r.pos.ne']
  rw [e]
  exact Negligible.mul_moderate h (Negligible.moderate k)

lemma tiny_sum {ι : Type} (s : Finset ι) {v : ι → U.H ℝ} {K}
    (h : ∀ i ∈ s, Negligible K (v i)) : Negligible K (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma coarse_sum {ι : Type} (s : Finset ι) {v : ι → U.H ℝ}
    (h : ∀ i ∈ s, r.Coarse (v i)) : r.Coarse (∑ i ∈ s, v i) := by
  rw [Coarse, Finset.sum_div]; exact tiny_sum _ h

lemma Broad.tiny (h : r.Broad) (d : r.radio.Decode 0 t) (k : r.Coarse t) :
    Negligible r.K t := by
  apply d.negligible
  rw [show t / r.radio.N = t / r.size * (r.size / r.N) by
    rw [← mul_div_assoc, div_mul_cancel₀ _ r.pos.ne']]
  exact Negligible.mul_moderate k h.balance

variable (r)

/-- Locking relative to size. -/
lemma coarse (f : ∀ i, X i → ℝ)
    (h : ∀ x : ∀ i, X i, Moderate r.K ((U.cls fun i => f i (x i)) / r.size)) :
    ∀ᶠ z in r.c.same X, r.Coarse (delta U z f) := by
  filter_upwards [r.c.lock (fun i y => f i y / (G i:ℝ))
    (fun x => by
      convert h x using 1
      unfold size; ultra with i; rfl)] with z hz
  unfold Coarse
  convert hz using 1
  unfold size delta; ultra with i; rw [sub_div]

lemma grid_coarse (y : ∀ i, X i → Grid d (G i)) :
    ∀ᶠ z in r.c.same X, ∀ j, r.Coarse (r.grid z y j) := by
  rw [eventually_all]
  intro j
  apply coarse
  intro x
  apply moderate_one.mono
  apply leO_of_abs_le
  unfold size digits; ultra with i
  rw [abs_one, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast (y i (x i) j).val_lt.le

variable {r}

lemma Broad.signal_coarse (h : r.Broad) (f : ∀ i, X i → θ.Word (n i)) :
    ∀ᶠ z in r.c.same X, r.Coarse (r.signal z f) :=
  r.coarse _ fun x => h.bounded (fun i => f i (x i))

lemma report (z : Couple X) {f : ∀ i, X i → 𝓞 E} {b : I → ℝ}
    (hb : Moderate r.K (U.cls b))
    (h : ∀ᶠ i in U.f, ∀ x, θ.r.Small (f i x) (b i)) :
    r.radio.Decode (delta U z (fun i x => θ.mark (n i) (θ.int (f i x))))
      (delta U z (fun i x => θ.r.σ (f i x))) := by
  exact (Radiogram.Decode.basic r.radio (fun i => f i (z i).1) b hb (h.mono fun _ a => a _)).sub
    (Radiogram.Decode.basic r.radio (fun i => f i (z i).2) b hb (h.mono fun _ a => a _))

lemma Sharp.report (h : r.Sharp) (z : Couple X) (f : ∀ i, X i → θ.Word (n i)) :
    r.radio.Decode (delta U z f) (r.signal z f) := by
  obtain ⟨_,_,_,_,_,_,hb,hw⟩ := h.costs
  convert Wire.report z (f := fun i x => (r.k i).L (f i x)) hb
    (hw.mono fun i hi x => (hi.small _).small) using 1
  unfold delta; ultra [hw] with i hi; simp [hi.lift]

  rfl

lemma Sharp.round (h : r.Sharp) (α : Point d I) (x : ∀ i, X i → ℝ) :
    ∀ᶠ z in r.c.same X,
      r.radio.Decode
        (delta U z fun i a => θ.mark (n i) (θ.int ((r.k i).Q (α i) (x i a))))
        (delta U z x) := by
  obtain ⟨C,_,_,_,_,hc,_,hs⟩ := h.costs
  let f i a := (r.k i).Q (α i) (x i a)
  have err (a : ∀ i, X i) : Moderate r.c.K (U.cls fun i => θ.r.σ (f i (a i)) - x i (a i)) := by
    apply hc.mono
    apply leO_of_abs_le
    ultra [hs] with i hi
    exact (hi.round _ _).near.trans (le_abs_self _)
  filter_upwards [r.c.lock (fun i a => θ.r.σ (f i a) - x i a) err] with z hz
  apply (Wire.report z (f := f) hc
    (hs.mono fun i hi a => (hi.round _ _).small)).alter
  convert hz using 1
  unfold delta; ultra with i; ring

lemma Sharp.row (h : r.Sharp) (α : Point d I) (y : ∀ i, X i → Grid d (G i)) :
    ∀ᶠ z in r.c.same X,
      r.radio.Decode (delta U z fun i a => (r.k i).row (α i) (y i a))
        ((r.vec α ⬝ᵥ r.grid z y) / r.W) := by
  filter_upwards [h.round α (fun i a => dialed (r.k i).W (α i) (y i a))] with z hz
  unfold Kick.row
  convert hz using 1
  unfold dotProduct vec grid delta W
  ultra with i

  simp [dialed,dotProduct,mul_sub,Finset.sum_sub_distrib,sub_div]

lemma col (r : Wire θ d n G U) (β : Point d I) (f : ∀ i, X i → θ.Word (n i)) :
    ∀ᶠ z in r.c.same X, ∀ j,
      r.c.read G (delta U z fun i a => (r.k i).col (β i) (f i a) j)
        (r.W * r.signal z f * r.vec β j) := by
  rw [eventually_all]
  intro j
  unfold Kick.col Kick.step
  filter_upwards [r.c.readFloor G (fun i a => (r.k i).W * (r.k i).val (f i a) * β i j)]
    with z hz
  convert hz using 1
  unfold W signal delta vec; ultra with i; ring

end Wire
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
