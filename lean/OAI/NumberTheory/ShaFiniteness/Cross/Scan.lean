module

public import OAI.NumberTheory.ShaFiniteness.Cross.Mesh
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
# The algebraic count in propagation

We will apply these lemmas to data in two categories. In the category of cold
spaces of bundles ("generic scan"), we'll have exactness for a sliding slot
mask: the rebate-computed loss in each gap is zero (on the cold side). In the
category on a hot bar ("special scan"), exactness can fail, but the error
will be absorbed in a rebate.

We read off a cut on a digit for each time gap; these will assemble into the
propagated flag. As in `Cross.Mesh`, we work backwards in time-indexing: instant
`0` is the largest time. A gap `i` is between `i.succ` (earlier) and
`i.castSucc` (later).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Cross

open OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj

variable {C : Stage} {n : ℕ}

/-- A scan from sections onto a single digit, with slot evaluation. -/
structure Scan (S D : C.Obj) (B : Fin (n+1) → C.Obj) where
  ev (i) : B i ⟶ₒ S
  digit (i : Fin n) : B i.castSucc ⟶ₒ D
  insert (i : Fin n) : B i.succ ⟶ₒ B i.castSucc
  inj (i) : Function.Injective (insert i)
  ker (i) : (digit i).ker = (insert i).range
  start : (B (.last _)).vol = 0

namespace Scan

variable {S D : C.Obj} {B : Fin (n+1) → C.Obj} (A : Scan S D B)

/-- The cut on the digit for gap `i`, for mask `M`. -/
def out (i : Fin n) (M : S.Cut) : D.Cut :=
  (A.digit i).map ((A.ev i.castSucc).comap M)

theorem out_mono (i : Fin n) : Monotone (A.out i) :=
  (A.digit i).map_mono.comp (A.ev i.castSucc).comap_mono

/-- The mask condition persists and reflects along insertions.
This holds when our prime-power digits act invertibly on the slot
and the mask is stable. -/
def Stable (M : S.Cut) : Prop :=
  ∀ i : Fin n,
    (A.insert i).comap ((A.ev i.castSucc).comap M) = (A.ev i.succ).comap M

variable {A} in
theorem Stable.inf {M N} (hM : A.Stable M) (hN : A.Stable N) :
    A.Stable (M ⊓ N) := by
  intro i
  simp only [Hom.comap_inf, hM i, hN i]

include A in
theorem len_start (U : (B (.last _)).Cut) : len U = 0 :=
  le_antisymm (U.len_le_vol.trans A.start.le) U.len_nonneg

theorem ker_inf (i : Fin n) (U : (B i.castSucc).Cut) :
    U ⊓ (A.digit i).ker = (A.insert i).map ((A.insert i).comap U) := by
  rw [A.ker, Hom.map_comap, inf_comm]

theorem len_digit (i : Fin n) (U : (B i.castSucc).Cut) :
    len ((A.digit i).map U) = len U - len ((A.insert i).comap U) := by
  rw [Hom.len_map, gap, A.ker_inf, Hom.len_map_of_injective (A.inj i)]

/-- Lower bound for the overlap with a test. -/
theorem test (M : S.Cut) (hM : A.Stable M) (f : Fin n → D.Cut)
    (hf : ∀ i, A.out i M ≤ f i)
    (Y : ∀ i, (B i).Cut)
    (hY : ∀ i, (A.insert i).comap (Y i.castSucc) ≤ Y i.succ)
    (Z : D.Cut) (hZ : ∀ i, (A.digit i).map (Y i.castSucc) ≤ Z)
    (W : S.Cut) (hW : (A.ev 0).map (Y 0) ≤ W) :
    len (Y 0) - gap W M ≤ ∑ i, len (f i ⊓ Z) := by
  let X (i) := Y i ⊓ (A.ev i).comap M
  calc
    _ ≤ len (X 0) := by
      have h : gap (Y 0) ((A.ev 0).comap M) ≤ gap W M := by
        rw [← Hom.gap_map]
        exact gap_mono_left hW _
      rwa [sub_le_comm]
    _ = ∑ i : Fin n, (len (X i.castSucc) - len (X i.succ)) := by
      rw [sum_steps (fun j => len (X j)), A.len_start, sub_zero]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have h : (A.digit i).map (X i.castSucc) ≤ f i ⊓ Z :=
        le_inf (((A.digit i).map_mono inf_le_right).trans (hf i))
          (((A.digit i).map_mono inf_le_left).trans (hZ i))
      refine le_trans ?_ (len_mono h)
      rw [A.len_digit]
      apply sub_le_sub le_rfl
      apply len_mono
      dsimp only [X]
      rw [Hom.comap_inf, hM i]
      exact inf_le_inf (hY i) le_rfl

/-- Ideal output length for a mask. -/
def ideal (_A : Scan S D B) (M : S.Cut) : ℝ :=
  (B 0).vol - (S.vol - len M)

theorem ideal_le {M : S.Cut} (hM : A.Stable M) :
    A.ideal M ≤ ∑ i, len (A.out i M) := by
  simpa only [ideal, gap, top_inf_eq, inf_top_eq, Obj.len_top] using
    A.test M hM (fun i => A.out i M) (fun _ => le_rfl) (fun _ => ⊤)
      (fun _ => le_top) ⊤ (fun _ => le_top) ⊤ le_top

/-- Output cut for a mask schedule (use mask as of the earlier time). -/
def output (m : Fin (n+1) → S.Cut) (i : Fin n) : D.Cut :=
  A.out i (m i.succ)

/-- Defect of hitting each mask increment in its time. -/
def defect (m : Fin (n+1) → S.Cut) (i : Fin n) : ℝ :=
  gap (m i.castSucc)
    ((A.ev i.castSucc).map ((A.ev i.castSucc).comap (m i.castSucc)) ⊔ m i.succ)

theorem sum_output {m : Fin (n+1) → S.Cut} (ha : Antitone m)
    (hs : ∀ j, A.Stable (m j)) (h₀ : m 0 = ⊤) :
    ∑ i, len (A.output m i) = A.ideal (m (.last _)) + ∑ i, A.defect m i := by
  let p (j) := len ((A.ev j).comap (m j)) - len (m j)
  have step (i : Fin n) :
      len (A.output m i) = (p i.castSucc - p i.succ) + A.defect m i := by
    rw [output, out, A.len_digit, hs _ i]
    have hm : m i.succ ≤ m i.castSucc := ha Fin.castSucc_lt_succ.le
    rw [defect, gap, inf_eq_right.mpr (sup_le ((A.ev i.castSucc).gc _ _ |>.mpr le_rfl) hm)]
    have h := (A.ev i.castSucc).gap_map ((A.ev i.castSucc).comap (m i.castSucc)) (m i.succ)
    rw [gap_eq_sup, gap, inf_eq_right.mpr ((A.ev i.castSucc).comap_mono hm)] at h
    dsimp only [p]
    linarith only [h]
  simp_rw [step]
  rw [Finset.sum_add_distrib, sum_steps]
  dsimp only [p, ideal]
  rw [h₀, Hom.comap_top, A.len_start, Obj.len_top, Obj.len_top]
  ring

/-! ## Penalty

In the special scan, we compare reduced outputs `f` to `out` cuts. For this
we use proximity evidence from digit projection. The penalty here is an
intrinsic version measuring only the discrepancy needed.
-/

def penalty (M : S.Cut) (f : Fin n → D.Cut) : ℝ :=
  2 * ∑ i, gap (A.out i M) (f i)

theorem penalty_nonneg (M f) : 0 ≤ A.penalty M f :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => gap_nonneg ..)

theorem penalty_le {m : Fin (n+1) → S.Cut} (ha : Antitone m)
    (hs : ∀ j, A.Stable (m j)) (h₀ : m 0 = ⊤)
    (f : Fin n → D.Cut) (hl : ∑ i, len (f i) = A.ideal (m (.last _))) :
    A.penalty (m (.last _)) f / 2 ≤ ∑ i, gap (f i) (A.output m i) + ∑ i, A.defect m i := by
  rw [penalty, mul_div_cancel_left₀ _ two_ne_zero]
  calc
    _ ≤ ∑ i, gap (A.output m i) (f i) := Finset.sum_le_sum fun i _ =>
      gap_mono_left (A.out_mono i (ha (Fin.le_last _))) _
    _ = _ := by
      simp_rw [gap, Finset.sum_sub_distrib, A.sum_output ha hs h₀, hl]
      simp_rw [inf_comm (f _) (A.output m _)]
      ring

theorem compare [C.Full] {M N : S.Cut} {f g : Fin n → D.Cut}
    (hM : A.Stable M) (hN : A.Stable N)
    (hf : ∑ i, len (f i) = A.ideal M)
    (hg : ∑ i, len (g i) = A.ideal N) :
    ∑ i, dist (f i) (g i) ≤ dist M N + A.penalty M f + A.penalty N g := by
  have key (x y : D.Cut) : dist x y = 2 * gap x y + len y - len x := by
    rw [dist_eq_d1, d1_eq, gap, gap, inf_comm]
    ring
  let z (i) := A.out i (M ⊓ N)
  calc
    _ ≤ ∑ i, ((2 * gap (A.out i M) (f i) + len (f i) - len (z i)) +
        (2 * gap (A.out i N) (g i) + len (g i) - len (z i))) := by
      apply Finset.sum_le_sum
      intro i _
      refine (dist_triangle _ (z i) _).trans ?_
      rw [dist_comm (f i), key, key (z i) (g i)]
      gcongr
      · exact gap_mono_left (A.out_mono i inf_le_left) _
      · exact gap_mono_left (A.out_mono i inf_le_right) _
    _ ≤ _ := by
      have h : A.ideal (M ⊓ N) ≤ ∑ i, len (z i) := A.ideal_le (hM.inf hN)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, hg]
      rw [dist_eq_d1, d1_eq, gap, gap, inf_comm N]
      unfold ideal at h ⊢
      unfold penalty
      linarith only [h]

end Scan
end OAI.NumberTheory.ShaFiniteness.Cross
