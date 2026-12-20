module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Height
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Compress
public import OAI.NumberTheory.RankCircuits.Pas.Axis
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

variable {S : Obj.{0}} {m : ℕˢ}

@[internal] def zHt (P : zMat S) : ℝˢ := ★(zHeight P)
@[internal] def zPas (m : ℕˢ) : zMat (HFin m) := ★(pasM m)
@[internal] def zDiff (m : ℕˢ) : zMat (HFin m) := ★(diffM m)
@[internal] def zShift (m : ℕˢ) (z : ℤˢ) : zMat (HFin m) := ★(shiftM m z)

@[internal] def hpShift (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ) : zMat S :=
  ★(x.vary (fun s => shiftM m (z s)))

@[internal] def hpNode (x : HP S (HFin m)) : S ⟶ᵢ fixed ℤ :=
  ★(fun s => x.get s)

@[internal] def hpHalf (x : HP S (HFin (2*m))) : HP S (HFin m) :=
  hpSub x ★(Port.half m)

@[internal] def hpCoin (x : HP S (HFin (2*m))) : HP S (fixed Bool) :=
  hpSub x ★(Port.coin m)

lemma zHt_nonneg (P : zMat S) : 0 ≤ zHt P := by
  standardize
  exact zHeight_nonneg P

lemma hpCoin_orth_half (x : HP S (HFin (2*m))) :
    hpOrth (hpCoin x) (hpHalf x) := by
  standardize
  exact (Port.coin_orth_half m).inside x

variable [HIdx S]

lemma zHt_zero : zHt (0 : zMat S) = 0 := by
  have h : HFinite S := inferInstance
  standardize with h
  exact zHeight_zero

lemma zHt_one : zHt (1 : zMat S) = 0 := by
  have h : HFinite S := inferInstance
  standardize with h
  exact zHeight_one

lemma zHt_neg (P : zMat S) : zHt (-P) = zHt P := by
  have h : HFinite S := inferInstance
  standardize with h
  exact zHeight_neg P

lemma zHt_add (P Q : zMat S) : zHt (P+Q) ≤ max (zHt P) (zHt Q) + 1 := by
  have h : HFinite S := inferInstance
  standardize with h
  exact zHeight_add P Q

lemma zHt_mul (P Q : zMat S) : zHt (P*Q) ≤ zHt P + zHt Q := by
  standardize
  exact zHeight_mul P Q

lemma zHt_hpShift (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ) {u : ℝˢ}
    (hu : 0 ≤ u) (hz : ∀ s, |(z s : ℝˢ)| ≤ m * hexp u) :
    zHt (hpShift x z) ≤ m * (6+u) := by
  have h : HFinite S := inferInstance
  standardize with h hu hz
  let := Fintype.ofFinite S
  exact zHeight_vary _ _ (by positivity) (fun s => zHeight_shiftM hu (hz s))

lemma hpShift_add (x : HP S (HFin m)) (z w : S ⟶ᵢ fixed ℤ)
    (hw : hpFree x w) :
    hpShift x (z+w) = hpShift x z * hpShift x w := by
  standardize with hw
  simp only [Pi.add_apply,shiftM_add]
  exact x.vary_mul _ _ (hw.map _)

lemma hpShift_zero (x : HP S (HFin m)) : hpShift x 0 = 1 := by
  standardize
  simp only [Pi.zero_apply,shiftM_zero]
  exact x.vary_one

omit [HIdx S] in
lemma hpShift_const (x : HP S (HFin m)) (z : ℤˢ) :
    hpShift x (iconst S z) = hpInf x (zShift m z) := by
  standardize; rfl

end OAI.NumberTheory.RankCircuits.Pas
