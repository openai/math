module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Stats
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace.TraceCube

/-!
# Movement rates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

structure Dial (L : Type) where
  addr : L
  sign : ℝ
  magnitude : |sign| = 1

variable {M : Ac.{0}} {J L : Type} [Fintype J]

namespace Book

variable (B : Book M J L) (q : Params)

/-- Unmoved base rate. -/
def fixed (Y : M) : ℝ := B.base Y / q.c

/-- Moved rate: give it an address with sign (dial), then the cube variable. -/
def rate (s : Dial L) (x : J → ℝ) (Y : M) : ℝ :=
  B.deg s.addr (s.sign • x) Y / q.c

/-- Rate gradient. -/
def grad (s : Dial L) (i : J) (Y : M) : ℝ :=
  s.sign * B.z s.addr i Y / q.c

lemma rate_eq (s : Dial L) (x : J → ℝ) (Y : M) :
    B.rate q s x Y = B.fixed q Y + ∑ i, x i * B.grad q s i Y := by
  simp only [rate, fixed, deg, increment, grad, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
    add_mul, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

lemma rate_zero (s : Dial L) : B.rate q s 0 = B.fixed q := by
  ext; simp [rate_eq]

lemma rate_neg (s : Dial L) (x : J → ℝ) (Y : M) :
    B.rate q s x Y + B.rate q s (-x) Y = 2 * B.fixed q Y := by
  simp only [rate_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring

lemma rate_hop [DecidableEq J] (s : Dial L) (x : J → ℝ) (i : J) (a : ℝ) (Y : M) :
    B.rate q s (CubeTrace.hop x i a) Y = B.rate q s x Y + a * B.grad q s i Y := by
  have hh (j : J) : CubeTrace.hop x i a j = x j + if j = i then a else 0 := by
    unfold CubeTrace.hop; split <;> simp
  simp [rate_eq, hh, add_mul, ite_mul, Finset.sum_add_distrib, add_assoc]

end Book

omit [Fintype J] in
lemma Dial.inCube (s : Dial L) {x : J → ℝ} (hx : InCube x) : InCube (s.sign • x) :=
  fun i => by simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, s.magnitude, one_mul] using hx i

variable [Abel M] {C D : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel D] [Measured D]

structure Regime (W : Backstage C M) (f : TFun C D) (B : Book M J L) (q : Params) :
    Prop extends Studio f W where
  valid : q.Valid
  tiny : q.Tiny (Fintype.card J)
  rules : B.Valid W (wt f) q.H q.δ

namespace Regime

variable {W : Backstage C M} {f : TFun C D} {B : Book M J L} {q : Params}
variable (h : Regime W f B q)

include h

lemma fixed : Permit W f (B.fixed q) q.R :=
  ⟨h.toStudio, ⟨fun _ _ _ _ _ hp => by simp [Book.fixed, h.rules.base.add hp, add_div],
                 fun X Y => by simp [Book.fixed, h.rules.base.scale, mul_div_assoc]⟩,
   h.valid.R_pos.le⟩

lemma grad (s : Dial L) (i : J) : Functional W (wt f) (B.grad q s i) :=
  ⟨fun _ _ _ _ _ hp => by
     simp only [Book.grad, (h.rules.z _ _).add hp, mul_add, add_div],
   fun X Y => by simp only [Book.grad, (h.rules.z _ _).scale]; ring⟩

lemma rate (s : Dial L) (x : J → ℝ) : Permit W f (B.rate q s x) q.R := by
  refine ⟨h.toStudio, ⟨?_, ?_⟩, h.valid.R_pos.le⟩
  · intro X Y Z i p hp
    simp only [Book.rate_eq, h.fixed.charge.add hp, (h.grad _ _).add hp, mul_add,
      Finset.sum_add_distrib]
    ring
  · intro X Y
    simp only [Book.rate_eq, h.fixed.charge.scale, (h.grad _ _).scale,
      mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

/-- Translated gradient budget on an interval between two cuts. -/
lemma interval (s : Dial L) (x : J → ℝ) (hx : InCube x)
    {Y : M} (U V : Sb Y) (hle : U ≤ V) :
    ∃ T : Sb Y, U ≤ T ∧ T ≤ V ∧
      let budget := q.R * (activeWt f W V.obj - activeWt f W U.obj) +
        (2 * B.rate q s x T.obj - B.rate q s x U.obj - B.rate q s x V.obj)
      ∑ i, |B.grad q s i V.obj - B.grad q s i U.obj| ≤ budget ∧
        ∀ i, |B.grad q s i V.obj - B.grad q s i U.obj| ≤ q.δ * budget := by
  let Y' := (U.proj.push V).obj

  obtain ⟨S,h₁,h₂⟩ := h.rules.grad s.addr _ (s.inCube hx) Y'
  obtain ⟨T,hUT,hTV,hT⟩ := IsAdditive.splice hle S
  refine ⟨T,hUT,hTV, ?_⟩
  intro budget
  have hc := h.valid.c_pos
  have hw := activeWt_add f W h.exact h.good
  let d := B.rate q s x
  have hd : IsAdditive d := (h.rate s x).charge.add
  have hb : q.H * wt f (W.see Y') / q.c + (d S.obj - d S.quot) ≤ budget := by
    dsimp only [budget]
    apply add_le_add
    · rw [hw.slice hle]
      exact (div_le_self (mul_nonneg h.valid.H_pos.le (wt_nonneg ..)) h.valid.c_one).trans
        (mul_le_mul_of_nonneg_right (h.valid.hS.trans h.valid.s_le) (wt_nonneg ..))
    · change _ ≤ 2 * d _ - d _ - d _
      linarith only [hd.slice hle, hT d hd, hd S.short]
  have he i : |B.grad q s i V.obj - B.grad q s i U.obj| =
      |B.z s.addr i Y'| / q.c := by
    rw [(h.grad s i).add.slice hle, Book.grad, abs_div, abs_of_pos hc, abs_mul,
      s.magnitude, one_mul]
  simp only [he]
  constructor
  · apply le_trans _ hb
    simp only [d, Book.rate, ← sub_div, ← add_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [h₁]

  · intro i
    apply le_trans _ (mul_le_mul_of_nonneg_left hb h.valid.δ_pos.le)
    simp only [d, Book.rate, ← sub_div, ← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hc.le
    linarith only [h₂ i]

end Regime

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
