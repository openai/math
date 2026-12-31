module

public import OAI.NumberTheory.Langlands.LatticeModifications.Contrast
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.NumericProof

import OAI.NumberTheory.Langlands.LatticeModifications.Contrast.Pair.Components
import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Point

/-! # The change in volume -/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler

open AG Space Vol Polynomial

variable {k : Type} [Field k] {X : Space k}
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {E : ι → QC X} {C C' : Cycle X d} {n : ι → ℕ}
    {H : R X} {w : ι → ℝ}

private lemma uniq (a b c : ℝ) (hc : c ≠ 0) (m : ℕ)
    (P Q : Polynomial ℝ)
    (h : ∀ j : ℝ, 0 < j → dp m j * c * a + j ^ (m+1) * P.eval j =
        dp m j * c * b + j ^ (m+1) * Q.eval j) : a = b := by
  let k := (m.factorial : ℝ)⁻¹ * c
  have hp : Polynomial.C (k*a) + Polynomial.X * P =
      Polynomial.C (k*b) + Polynomial.X * Q := by
    apply eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
    intro j (hj : 0 < j)
    simp only [Set.mem_ofPred_eq,eval_add,eval_mul,eval_C,eval_X]
    apply mul_left_cancel₀ (pow_ne_zero m hj.ne')
    specialize h j hj
    rw [dp, smul_eq_mul] at h
    dsimp [k]
    linear_combination h
  simpa [k,m.factorial_ne_zero,hc] using congrArg (eval 0) hp


lemma Formula.ne (h : Formula E C n H w) (h' : Formula E C' n H w)
    (hw : ∀ i, 0 < w i)
    (ne : integral C (dp d H) ≠ integral C' (dp d H)) :
    ∃ j, 0 < j ∧ volume E C n H w j ≠ volume E C' n H w j := by
  by_contra! eq
  obtain ⟨P,hP⟩ := h.leading
  obtain ⟨Q,hQ⟩ := h'.leading
  refine ne (uniq _ _ (∏ i, (w i)⁻¹ ^ n i) ?_ (∑ i, n i) P Q
    (fun j hj => by rw [← hP j hj.le, ← hQ j hj.le, eq j hj]))
  exact (Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hw i)) _)).ne'

end OAI.NumberTheory.Langlands.LatticeModifications.Euler

namespace OAI.NumberTheory.Langlands.LatticeModifications.Contrast

open AG Space Euler Vol

variable {k : Type} [Field k] {X : Space k}
    {P : Pair X}

private lemma mem_pol (P : Pair X) (l mu : ℝ) :
    pol P l mu ∈ I P.next.space := by
  have h := (((((c_same P.L.cls).pull P.π).smul (l+1)).add
    ((c_same P.Q.cls).smul mu)).pull P.next.π).add (c_same P.next.Q.cls)
  simpa only [pol,pow_one] using h.left

variable [Grass.API] [HigherAPI] [PBPushAPI] [ProperAPI] [GLengthExact k]

/-- Vertical degree for polarization. -/
private lemma vertical (h : Components P) (a : R X)
    (ha : a ∈ I X ^ 1) :
    deg _ (dp 2 (bc P.vert.π a + bc P.up (c P.next.Q.cls))) =
      deg X a + deg _ (dp 2 (bc P.up (c P.next.Q.cls))) := by
  let b := bc P.up (c P.next.Q.cls)
  have e : dp 2 (bc P.vert.π a + b) = (2:ℝ)⁻¹ • bc P.vert.π (a*a) +
      bc P.vert.π a * b + dp 2 b := by
    rw [dp,dp, add_sq, mul_assoc, two_mul, ← two_smul ℝ, smul_add,smul_add,smul_smul,
      map_mul, ← sq]
    norm_num [Nat.factorial]

  have e1 : deg _ (bc P.vert.π (a*a)) = 0 := by
    rw [deg_bc P.vert.rank h.baseIntegral.proper (by decide)]
    apply deg_vanish h.baseIntegral.toProperDim
    rw [pow_add]
    exact Ideal.mul_mem_mul ha ha
  have e2 : deg _ (bc P.vert.π a * b) = deg X a := by
    rw [show b = _ from bc_c .., Pic.pull_cls]
    simpa only [pow_one] using deg_hyper_bc h.baseIntegral.proper P.next.rank
      h.vert_square a (by decide : 1 < 2)
  rw [e,map_add,map_add,map_smul,e1,e2,smul_zero,zero_add]


private lemma delta (h : Components P) (l mu : ℝ)
    (hp : deg X (c P.L.cls) = 1) :
    integral (full h) (dp 2 (pol P l mu)) =
      ((l + 1) + mu * deg X (bc P.zero (c P.Q.cls)) +
        deg _ (dp 2 (bc P.up (c P.next.Q.cls)))) +
      integral (graph h) (dp 2 (pol P l mu)) := by
  have ec : ∀ x, integral (full h) x =
      deg _ (bc P.up x) + integral (graph h) x := by simp [full,integral]
  rw [ec]
  congr 1
  rw [dp,map_smul,map_pow, ← dp, pol, map_add, ← bc_comp, h.vert_square.w, bc_comp,
    map_add (bc P.zero), map_smul,map_smul, ← bc_comp,
    show P.zero ≫ P.π = 𝟙 X from rfl, bc_id,
    vertical h, map_add,map_smul,map_smul,hp]
  · simp
  · exact (((c_same _).smul _).add (((c_same _).pull _).smul _)).left


private lemma distinct (h : Components P) (hp : deg X (c P.L.cls) = 1) : Distinct h := by
  intro l mu
  have : ∃ t ∈ ({l,l+1} : Set ℝ),
      integral (graph h) (dp 2 (pol P t mu)) ≠ integral (full h) (dp 2 (pol P t mu)) := by
    by_contra! bad
    have b := bad l (by simp)
    have c := bad (l+1) (by simp)
    rw [delta h _ _ hp] at b c
    linarith only [b,c]
  obtain ⟨t,ht,ne⟩ := this
  refine ⟨t,ht,fun E he w hw => ?_⟩
  have F (C : Cycle P.next.space 2) : Formula E C (fun _ => 1) (pol P t mu) w :=
    (theorem_of_API k).formula C he (fun _ => Nat.zero_lt_one) (mem_pol P t mu) hw
  exact (F _).ne (F _) hw ne

variable (k)

public theorem contrast : Theorem k where
  components := Pair.start_components
  split := Pair.split _
  distinct := distinct _ (by
    simpa only [start,Pair.Q,pow_one] using deg_space (d := 1) (basePair k).rank)

end OAI.NumberTheory.Langlands.LatticeModifications.Contrast
