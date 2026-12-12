module

public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Code

/-!
# Finite-field displacement probes

Over any field:

* Pull rows back along A or B displacement matrices.
* At a good point `z`, argument-space rows of point form `v ⊗ evalVec z` can be
  obtained (simultaneously for a slot of B positions).
* Focus on pulling back along A just the χ track (pullback along B would be zero).
  Then at the point we get at least a hyperplane of rows, cut out by a defect functional
  on `v`. This varies with `z` according to the moving coefficients `u/d`.
  The two padding directions are point rows; when translated to certain points
  a combination lands on the hyperplane.
* Using an interpolation sample, deduce full ranks and reachability with padding for A.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness

open Matrix MvPolynomial PolyAction

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}

variable {k : Type} [Field k] {l : ℕ}

structure Good (z : Coord ι ν → k) : Prop where
  d_ne : aeval z H.d ≠ 0
  unit : IsUnit (H.c.map (aeval z))
  surj : Function.Surjective (vecMul · (bFrame H.fstLane (H.c.map (aeval z))))

/-- Point row, linear in lane weights. -/
def pointRow {α : Type*} (J : ℕ) (z : Coord ι ν → k) :
    (α → k) →ₗ[k] (α × Mon (Coord ι ν) J → k) where
  toFun v im := v im.1 * evalVec J z im.2
  map_add' v w := by funext; exact add_mul ..
  map_smul' c v := by funext; exact mul_assoc ..

omit [Fintype ι] [DecidableEq ι] [Fintype ν] in
lemma pointRow_apply {α : Type*} (z : Coord ι ν → k) (v : α → k) (i : α)
    (m : Mon (Coord ι ν) J) :
    pointRow J z v (i,m) = v i * evalVec J z m := rfl

/-- Interpolation sample consisting of good points. -/
structure Sample (pt : Mon (Coord ι ν) J → Coord ι ν → k) : Prop where
  good (j) : H.Good (pt j)
  basis : ∃ b : Module.Basis (Mon (Coord ι ν) J) k (Mon (Coord ι ν) J → k),
    ∀ j, b j = evalVec J (pt j)

variable {pt : Mon (Coord ι ν) J → Coord ι ν → k} {z : Coord ι ν → k}

lemma Sample.expand {α : Type*} {H : Witness G x y} (hs : H.Sample pt)
    (r : α × Mon (Coord ι ν) J → k) :
    ∃ v : Mon (Coord ι ν) J → α → k, ∑ j, pointRow J (pt j) (v j) = r := by
  obtain ⟨b,hb⟩ := hs.basis
  refine ⟨fun j i => b.repr (fun m => r (i,m)) j, ?_⟩
  funext im
  rcases im with ⟨i,m⟩
  rw [Finset.sum_apply]
  simp only [pointRow_apply, ← hb]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using congrFun (b.sum_repr (fun m => r (i,m))) m

def chiSet (J N : ℕ) : Finset (H.Space J N) :=
  {none} ×ˢ Finset.univ

lemma card_chiSet :
    (H.chiSet J N).card =
    H.e * Fintype.card (Mon (Coord ι ν) (H.deg J N)) := by
  simp [chiSet, Track]

def pullA (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgA J → k) :=
  vecMulLinear <| (H.matA J N l).map (Int.castRingHom k)

def pullB (J N l : ℕ) :
    (H.Space J N → k) →ₗ[k] (H.ArgB J → k) :=
  vecMulLinear <| (H.matB J N l).map (Int.castRingHom k)

lemma pullB_zero (r : H.Space J N → k) (h : ∀ w, w ∉ H.chiSet J N → r w = 0) :
    H.pullB J N l r = 0 := by
  funext p
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : w ∈ H.chiSet J N
  · rcases w with ⟨t,a⟩
    simp [chiSet] at hw
    subst t
    exact mul_eq_zero_of_right _ (Int.cast_zero)
  · exact mul_eq_zero_of_left (h w hw) _

/-! ### A -/

def Reachable (N l : ℕ) (u : H.ArgA J → k) : Prop :=
  ∃ r, (∀ w, w ∉ H.chiSet J N → r w = 0) ∧ H.pullA J N l r = u

def defect (z : Coord ι ν → k) : (Fin (H.e+1) → k) →ₗ[k] k where
  toFun v := v (Fin.last _) - ((v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.u)) / aeval z H.d
  map_add' v w := by
    rw [Pi.add_apply, show (v+w) ∘ Fin.castSucc = v ∘ Fin.castSucc + w ∘ Fin.castSucc from rfl,
      add_dotProduct, add_div]
    ring
  map_smul' c v := by
    rw [Pi.smul_apply, show (c • v) ∘ Fin.castSucc = c • (v ∘ Fin.castSucc) from rfl,
      smul_dotProduct]
    simp only [smul_eq_mul, RingHom.id_apply]
    ring

private lemma findRow (hz : H.Good z) (N l : ℕ) (w : Fin H.e → k) :
    ∃ b, (aeval z H.d ^ (N-l+1)) • (b ᵥ* (H.c.map (aeval z) ^ l)) = w := by
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr (hz.unit.pow l)
    ((aeval z H.d ^ (N-l+1))⁻¹ • w)
  beta_reduce at hb
  exact ⟨b, by rw [hb, smul_inv_smul₀ (pow_ne_zero _ hz.d_ne)]⟩

lemma reachable_of_defect (J : ℕ) (hz : H.Good z) (hl : l ≤ N)
    (v : Fin (H.e+1) → k) (h : H.defect z v = 0) :
    H.Reachable N l (pointRow J z v) := by
  obtain ⟨b,hb⟩ := H.findRow hz N l (v ∘ Fin.castSucc)
  refine ⟨H.tagRow (H.probe z b) 0 0, ?_, ?_⟩
  · rintro ⟨(_|j|j),p⟩ hw
    · simp [chiSet] at hw
    all_goals rfl
  · funext p
    rcases p with ⟨i,m⟩
    rw [pullA, vecMulLinear_apply, row_matA, probe_dot_column _ hl, pointRow_apply]
    simp only [Pi.zero_apply, zero_dotProduct, ite_self, Finset.sum_const_zero, add_zero]
    congr 1
    apply (mul_right_cancel₀ hz.d_ne)
    have HH : (v ∘ Fin.castSucc) ⬝ᵥ (aeval z ∘ H.seed i) = v i * aeval z H.d := by
      induction i using Fin.lastCases with
      | last => rw [seed_top]; exact ((eq_div_iff hz.d_ne).mp (sub_eq_zero.mp h)).symm
      | cast j => rw [aeval_seed_low, dotProduct_single]; rfl
    rw [← HH, ← hb, smul_dotProduct, smul_eq_mul, pow_succ]
    ring

/-- Lane weights for the linear term of padding. -/
def topLane : Fin (H.e+1) → k := Pi.single (Fin.last _) 1

lemma defect_topLane : H.defect z H.topLane = 1 := by
  have hc : H.topLane ∘ Fin.castSucc = (0 : Fin H.e → k) := by
    funext j
    simp [topLane]
  change (_ : k) - (_ : k) = _
  rw [hc, zero_dotProduct, zero_div, sub_zero, topLane, Pi.single_eq_same]

private lemma defect_single (i : Fin H.e) :
    H.defect z (Pi.single i.castSucc 1) = -(aeval z (H.u i) / aeval z H.d) := by
  have hc : (Pi.single i.castSucc 1) ∘ Fin.castSucc = (Pi.single i 1 : Fin H.e → k) := by
    funext j
    simp [Pi.single_apply]
  change (_ : k) - (_ : k) = _
  rw [hc, single_dotProduct, one_mul]
  simp

/-- Lane weights for the quadratic term of padding. -/
def oblique (z : Coord ι ν → k) (i : Fin H.e) : Fin (H.e+1) → k :=
  Pi.single i.castSucc 1 + (aeval z (H.u i) / aeval z H.d) • H.topLane

lemma reachable_oblique (J : ℕ) (hz : H.Good z) (hl : l ≤ N) (i : Fin H.e) :
    H.Reachable N l (pointRow J z (H.oblique z i)) := by
  apply H.reachable_of_defect J hz hl
  rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul, mul_one,
      neg_add_cancel]

/-- Padding redundancy simultaneous across slots. -/
lemma reachable_shift (J N : ℕ) (i : Fin H.e) {z z' : Coord ι ν → k} (hz' : H.Good z')
    (h : aeval z (H.u i) / aeval z H.d ≠ aeval z' (H.u i) / aeval z' H.d) :
    ∃ a : k, ∀ l ≤ N, H.Reachable N l
      (pointRow J z' H.topLane + a • pointRow J z' (H.oblique z i)) := by
  have hn : H.defect z' (H.oblique z i) ≠ 0 := by
    rw [oblique, map_add, defect_single, map_smul, defect_topLane, smul_eq_mul,
      mul_one, add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr h
  use -(H.defect z' (H.oblique z i))⁻¹
  intro l hl
  rw [← map_smul, ← map_add]
  apply H.reachable_of_defect J hz' hl
  rw [map_add, defect_topLane, map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hn]
  exact add_neg_cancel 1

/-- Padding one row per point suffices to fill A in each slot. -/
lemma reachable_fill (hs : H.Sample pt) (hl : l ≤ N) (r : H.ArgA J → k) :
    ∃ t : Mon (Coord ι ν) J → k,
      H.Reachable N l (r - ∑ j, t j • pointRow J (pt j) H.topLane) := by
  obtain ⟨v,rfl⟩ := hs.expand r
  let t j := H.defect (pt j) (v j)
  refine ⟨t, ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hp (j) :
      H.Reachable N l (pointRow J (pt j) (v j) - t j • pointRow J (pt j) H.topLane) := by
    rw [← map_smul, ← map_sub]
    apply H.reachable_of_defect J (hs.good j) hl
    rw [map_sub, map_smul, defect_topLane, smul_eq_mul, mul_one, sub_self]
  choose u hu he using hp
  refine ⟨∑ j, u j, ?_, by simp only [map_sum, he]⟩
  intro w hw
  simp only [Finset.sum_apply, hu _ _ hw, Finset.sum_const_zero]

private lemma pull_top (J : ℕ) (hz : H.Good z) (hl : l ≤ N) :
    pointRow J z H.topLane ∈ LinearMap.range (H.pullA J N l) := by
  have := H.e_pos
  let j : Fin H.e := ⟨H.e-1, by omega⟩
  obtain ⟨b,hb⟩ := H.findRow hz N l (fun _ => 1)
  refine ⟨H.tagRow 0 (Pi.single j (H.probe z b)) 0, ?_⟩
  funext p
  rcases p with ⟨i,m⟩
  rw [pullA, vecMulLinear_apply, row_matA, zero_dotProduct, zero_add, pointRow_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, topLane]
    induction i using Fin.lastCases with
    | last =>
      have hd : H.diff (Fin.last _) j = 0 := Fin.ext (by simp [diff, j])
      rw [Fin.val_last, ite_eq_left j.isLt, hd, probe_dot_zero _ hl, Pi.single_eq_same]
      exact congrArg (· * evalVec J z m) (congrFun hb H.fstLane)
    | cast i =>
      rw [ite_eq_right (by simp [j]; omega)]
      simp
  · intro i _ h
    rw [Pi.single_eq_of_ne h, zero_dotProduct, ite_self]

lemma surj_pullA (hs : H.Sample pt) (hl : l ≤ N) :
    Function.Surjective (H.pullA (k:=k) J N l) := by
  intro r
  obtain ⟨t,v,-,hv⟩ := H.reachable_fill hs hl r
  change r ∈ LinearMap.range (H.pullA J N l)
  rw [← (eq_sub_iff_add_eq.mp hv)]
  exact add_mem (LinearMap.mem_range_self _ _) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (H.pull_top J (hs.good j) hl))

/-! ### B -/

private lemma solveShifted {e : ℕ} (i : Fin e) {C : Matrix (Fin e) (Fin e) k}
    (hc : IsUnit C) (hf : Function.Surjective (vecMul · (bFrame i C)))
    (l : ℕ) (v : Fin (2*e) → k) :
    ∃ p q : Fin e → k, ∀ a,
      -((l+a.val : ℕ) : k) * ((p ᵥ* (C ^ (l+a.val))) i) +
        (q ᵥ* (C ^ (l+a.val))) i = v a := by
  obtain ⟨w,hw⟩ := hf v
  let p₀ := w ∘ Sum.inr
  let q₀ := w ∘ Sum.inl
  obtain ⟨p,hp⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) p₀
  obtain ⟨q,hq⟩ := vecMul_surjective_iff_isUnit.mpr (hc.pow l) (q₀ + (l:k) • p₀)
  beta_reduce at hp hq hw
  refine ⟨p,q,fun a => ?_⟩
  have hv : (q₀ ᵥ* (C ^ a.val)) i + (- (a.val:k)) * ((p₀ ᵥ* (C ^ a.val)) i) = v a := by
    rw [← hw]
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, bFrame, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [pow_add, ← vecMul_vecMul, hp, ← vecMul_vecMul, hq, add_vecMul, smul_vecMul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_add, ← hv]
  ring

private lemma pullB_point (J : ℕ) (hz : H.Good z)
    (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N) (v : Fin (2*H.e) → Fin H.e → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = pointRow J z (v a) := by
  choose p q hpq using fun i =>
    solveShifted H.fstLane hz.unit hz.surj l
      (fun a => v a i / (aeval z H.d ^ (N-(l+a.val)+1)))
  refine ⟨H.tagRow 0 (fun i => H.probe z (p i)) (fun i => H.probe z (q i)), ?_⟩
  intro a
  funext im
  rcases im with ⟨i,m⟩
  rw [pullB, vecMulLinear_apply, row_matB, probe_dot_zero _ (hl a), probe_dot_zero _ (hl a),
    pointRow_apply, ← (eq_div_iff (pow_ne_zero _ hz.d_ne)).mp (hpq i a)]
  ring

lemma surj_pullB (hs : H.Sample pt) (hl : ∀ a : Fin (2*H.e), l+a.val ≤ N)
    (r : Fin (2*H.e) → H.ArgB J → k) :
    ∃ u, ∀ a, H.pullB J N (l+a.val) u = r a := by
  choose v hv using fun a => hs.expand (r a)
  choose u hu using fun j => H.pullB_point J (hs.good j) hl (fun a => v a j)
  refine ⟨∑ j, u j, fun a => ?_⟩
  rw [map_sum, ← hv]
  exact Finset.sum_congr rfl (fun j _ => hu j a)

/-! ### A principal open of good points -/

def frameIndex : Fin (2*H.e) ≃ (Fin H.e ⊕ Fin H.e) :=
  Fintype.equivOfCardEq (by simp [two_mul])

def frameDet : MvPolynomial (Coord ι ν) ℤ :=
  ((bFrame H.fstLane H.c).submatrix H.frameIndex id).det

def goodPoly : MvPolynomial (Coord ι ν) ℤ :=
  H.d * H.c.det * H.frameDet

lemma aeval_frameDet :
    aeval z H.frameDet =
      ((bFrame H.fstLane (H.c.map (aeval z))).submatrix H.frameIndex id).det := by
  let f := (aeval z (R:=ℤ)).toRingHom
  rw [show bFrame H.fstLane (H.c.map (aeval z)) = _ from bFrame_map _ _ f]
  exact RingHom.map_det f _

lemma goodPoly_ne : H.goodPoly ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (fun e => H.d_ne (by rw [e, map_zero])) H.det_ne)
  suffices aeval x H.frameDet ≠ 0 from fun e => this (by rw [e, map_zero])
  rw [aeval_frameDet, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← mulVec_surjective_iff_isUnit]
  intro r
  obtain ⟨v,hv⟩ := H.frame.surjective (r ∘ H.frameIndex.symm)
  refine ⟨v, funext fun i => ?_⟩
  exact (congrFun hv (H.frameIndex i)).trans (by simp)

lemma good_of_aeval_ne (h : aeval z H.goodPoly ≠ 0) : H.Good z := by
  have hdet : aeval z H.c.det = (H.c.map (aeval z)).det :=
    RingHom.map_det (aeval z (R:=ℤ)).toRingHom H.c
  rw [goodPoly, map_mul, map_mul, hdet, aeval_frameDet] at h
  obtain ⟨h,hf⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hd,hc⟩ := mul_ne_zero_iff.mp h
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det] at hc hf
  refine ⟨hd,hc,?_⟩
  intro r
  obtain ⟨b,hb⟩ := vecMul_surjective_iff_isUnit.mpr hf r
  refine ⟨b ∘ H.frameIndex.symm, Eq.trans ?_ hb⟩
  funext i
  simp only [vecMul, dotProduct, Function.comp_apply, submatrix_apply, id_eq]
  rw [← H.frameIndex.sum_comp]
  simp

end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
