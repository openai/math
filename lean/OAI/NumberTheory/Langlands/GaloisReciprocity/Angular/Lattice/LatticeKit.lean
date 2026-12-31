module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice.LatticeRotation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.ZCoarse

/-!
# Construction of the y-vector kit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice

/-- Use a lattice ball of radius cost 40 both for the outer boxes and for jitter. -/
def kit (L : ℝ) (r : ℕ) : YKit r where
  Box := Box L r
  offset b := real b.z
  Noise := Box L r
  jitter t := t.z
  rot U := rot L U
  coarse y := (y.1, ZCoarse.coarse L ∘ y.2)

variable {L : ℝ} {r n : ℕ}

/-- Guard every coordinate of the mesh. -/
def Protected (k : ℤ) (y : Grid L r n) : Prop :=
  ∀ i, Guard (n * cost L k) (y.2 i)

section

variable [NeZero n]

lemma scaled (y : Grid L r n) :
    real (corner y) = (n : ℝ) • (kit L r).point y := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, YKit.point, mul_add, mul_div_cancel₀ _ hn,
    real, corner, encode]
  push_cast
  rfl

lemma corner_shift {k : ℤ} {y : Grid L r n} (hy : Protected k y) {u : Disp r}
    (hu : ∀ i, |(u i : ℝ)| ≤ n * cost L k) :
    corner ((kit L r).shift (reduce n u) y) = corner y + u := by
  ext i
  change _ + ((y.2 i + u i).val : ℤ) = (_ + _) + _
  rw [(hy i).val_add (hu i), ← add_assoc]
  rfl

end

variable [Tall L]

section

variable [Huge L n]

lemma n_wins {i j : ℤ} (h : i ≤ 2000 + j) :
    cost L i ≤ n * cost L j :=
  (cost_le h).trans ((cost_add ..).trans_le
    (mul_le_mul_of_nonneg_right Huge.huge (cost_pos ..).le))

lemma usual_protected (hr : Fits L r) (k : ℤ) (hk : 0 ≤ 2000 + k) :
    Usual (cost L (1+(1+k))) (Protected k : Grid L r n → Prop) := by
  have := huge_neZero L n
  have hn := (cost_zero L).ge.trans (n_wins (n := n) hk)
  exact Usual.all_fin hr.le (fun i => ((usual_guard_rel hn le_rfl).eval i).snd)

set_option backward.isDefEq.respectTransparency.types false in
lemma fine (hr : Fits L r) : (kit L r).Fine L n := by
  have := huge_neZero L n
  have hn := huge_pos L n
  constructor
  · intro y i
    have hc := Box.coord y.1 i
    have hm : |((y.2 i).val : ℝ) / n| ≤ cost L 0 := by
      rw [abs_of_nonneg (by positivity), cost_zero, div_le_one hn]
      exact Nat.cast_le.mpr (y.2 i).val_lt.le
    exact (abs_add_le ..).trans ((add_le_add hc hm).trans
      ((add_cost_le ..).trans (cost_le (j := 100) (by decide))))
  · intro y a b he
    exact Box.reduce_inj_cost ((cost_le (by decide)).trans Huge.huge)
      (add_left_cancel (congrArg Prod.snd he))

  · rw [← cost_neg_ten]
    have hc := Usual.all_fin hr.le (fun i => (ZCoarse.good L n).stable.eval i)
    refine (hc.snd.fst.relax (by decide)).imp ?_
    intro z hz
    exact Prod.ext rfl (funext fun i => hz i _ (Box.coord z.2 i))
  · exact fun _ => rfl
  · intro y i
    unfold YKit.point
    rw [show ((kit L r).coarse y).1 = y.1 from rfl, add_sub_add_left_eq_sub, ← sub_div,
      abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne']
    exact ((ZCoarse.good L n).close _).trans (cost_le (j := 70) (by decide))
  · intro U hu
    rw [← cost_neg_ten]
    refine ((usual_interior hr).fst.relax (by decide)).imp ?_
    intro y hy i
    have h := (abs_le_len _ i).trans (rotates hr hu y hy)
    rw [scaled, scaled, hu.map_smul, ← smul_sub, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos hn, Pi.sub_apply, cost_one] at h
    exact h
  · intro u hu
    rw [← cost_neg_ten]
    refine ((usual_protected hr (-15) (by decide)).relax (by decide)).imp ?_
    intro y hy i
    have he := congrArg real (corner_shift hy (u := u) (fun j => by
      have := hu j
      rw [div_eq_mul_inv, ← cost_neg_natCast] at this
      exact this))
    rw [real_add, scaled, scaled] at he
    apply mul_left_cancel₀ hn.ne'
    rw [mul_add, mul_div_cancel₀ _ hn.ne']
    exact congrFun he i

end

lemma good (hr : Fits L r) : (kit L r).Good L where
  card_box := Box.card_bound.trans (pow_le_pow_left₀ (cost_pos ..).le
    (cost_le (j := 100) (by decide)) _)
  card_noise := Box.card_bound.trans (pow_le_pow_left₀ (cost_pos ..).le
    (cost_le (j := 51) (by decide)) _)
  offset b i := (Box.coord b i).trans (cost_le (j := 100) (by decide))
  fine {n} hn :=
    haveI : Huge L n := ⟨hn⟩
    fine hr

section

variable [Huge L n]

lemma corner_report {y : Grid L r n} (hy : Protected (-20) y)
    {u : Disp r} (hu : len (real u) ≤ n * cost L (-30))
    (t : Box L r) :
    corner ((kit L r).report u y t) = corner y + u + t.z := by
  have := huge_neZero L n
  have he : (kit L r).report u y t = (kit L r).shift (reduce n (u + t.z)) y :=
    Prod.ext rfl (by rw [reduce_add]; exact add_assoc ..)
  rw [he, add_assoc]
  refine corner_shift hy fun i => (abs_le_len (real _) i).trans ?_
  rw [real_add]
  apply (len_add ..).trans
  apply (add_le_add hu (t.ok.trans
    (n_wins (n := n) (j := -30) (by decide)))).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_cost_le ..).trans (cost_le (by decide))) (by positivity)

lemma spin (hr : Fits L r) {U : Vec r → Vec r} (hu : Orthogonal U)
    {u v : Disp r} (hc : len (real u) ≤ n * cost L (-40))
    (h : len (U (real u) - real v) ≤ cost L 10)
    (y : Grid L r n) (t : Box L r)
    (hy : Protected (-20) y) (hy' : Protected (-20) (rot L U y))
    (hi : y.1.Interior) (ht : t.Interior) :
    ∃ t', rot L U ((kit L r).report u y t) = (kit L r).report v (rot L U y) t' := by
  have := huge_neZero L n
  let y₁ := (kit L r).report u y t
  have he : corner y₁ = corner y + u + t.z :=
    corner_report hy (hc.trans (mul_le_mul_of_nonneg_left (cost_le (by decide))
      (by positivity))) t
  have hv : len (real v) ≤ n * cost L (-30) := by
    rw [← sub_sub_cancel (U (real u)) (real v)]
    apply (len_sub ..).trans
    rw [hu.len_eq]
    apply (add_le_add hc (h.trans (n_wins (n := n) (j := -40) (by decide)))).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((add_cost_le ..).trans (cost_le (by decide))) (by positivity)
  let z := corner (rot L U y₁) - (corner (rot L U y) + v)
  let e (x : Grid L r n) := real (corner (rot L U x)) - U (real (corner x))
  have hez : real z =
      U (real t.z) + ((e y₁ - e y) + (U (real u) - real v)) := by
    have hs (a b : Disp r) : real (a-b) = real a - real b := by ext; simp [real]
    unfold z e
    rw [hs, real_add, he, real_add, real_add, hu.map_add, hu.map_add]
    abel
  have hz : len (real z) ≤ cost L 40 := by
    rw [hez]
    have hd : len (e y₁ - e y) ≤ cost L 2 :=
      (len_sub ..).trans ((add_le_add (rotates hr hu y₁ hi) (rotates hr hu y hi)).trans
        (add_cost_le ..))
    apply (len_add ..).trans
    rw [hu.len_eq]
    exact (add_le_add (show _ ≤ _ - cost L 12 from ht)
      ((len_add ..).trans ((add_le_add hd h).trans ((add_cost_le ..).trans
        (cost_le (j := 12) (by decide)))))).trans_eq (sub_add_cancel ..)
  refine ⟨(⟨z,hz⟩ : Box L r), corner_inj ?_⟩
  rw [corner_report hy' hv]
  exact (add_sub_cancel ..).symm

end

lemma quiet (hr : Fits L r) : (kit L r).Quiet L := by
  have hi := usual_interior hr
  constructor
  · refine (hi.relax (by decide)).imp ?_
    intro t ht u hu
    have : len (real (t.z + u)) ≤ cost L 40 := by
      rw [real_add]
      exact (len_add ..).trans ((add_le_add ht (hu.trans (cost_le (j := 12) (by decide)))).trans_eq
        (sub_add_cancel ..))
    exact ⟨⟨_,this⟩, rfl⟩
  · intro U hu n _ u v hc h
    have := huge_neZero L n
    have hp := usual_protected (n := n) hr (-20) (by decide)
    rw [← cost_neg_ten]
    refine ((((hp.meet (hp.equiv (rot L U))).meet hi.fst).fst.meet hi.snd).relax
      (by decide)).imp ?_
    rintro ⟨y,t⟩ ⟨⟨⟨hy, hy'⟩,hi⟩,ht⟩
    exact spin hr hu hc h y t hy hy' hi ht

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Lattice
