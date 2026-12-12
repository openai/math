module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.CovBasis

/-! # Bigrading on complex differential forms

Two-parameter scaling `twist c d` acts as c^p d^q on forms of type (p,q).
We use an eigenspace test for holomorphic degree p analogous to the
`HasDeg` test for total degree.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module Wirtinger
open Complex (I)
open scoped ComplexConjugate QuickTower

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]

/-- Scaling in holomorphic and antiholomorphic degree. -/
def twist (c d : ℂ) : Ext E →ₐ[ℂ] Ext E := map (c • plus + d • minus)

theorem twist_ι (c d : ℂ) (ℓ : Cov E) :
    twist c d (ι ℓ) = c • ι (plus ℓ) + d • ι (minus ℓ) := by
  simp [twist]

theorem twist_ι_plus {ℓ : Cov E} (h : IsPlus ℓ) (c d : ℂ) :
    twist c d (ι ℓ) = c • ι ℓ := by simp [twist_ι, h.plus_eq, h.minus_eq]

theorem twist_ι_minus {ℓ : Cov E} (h : IsMinus ℓ) (c d : ℂ) :
    twist c d (ι ℓ) = d • ι ℓ := by simp [twist_ι, h.plus_eq, h.minus_eq]

theorem twist_diag (c : ℂ) : twist (E := E) c c = scale c := by
  refine hom_ext fun ℓ => ?_
  rw [twist_ι, ← smul_add, ← map_add, plus_add_minus, scale_ι]

@[simp] theorem twist_one_one : twist 1 1 = AlgHom.id ℂ (Ext E) := by simp [twist_diag]

theorem twist_comp (c d c' d' : ℂ) :
    (twist (E := E) c d).comp (twist c' d') = twist (c * c') (d * d') := by
  ext; simp [twist_ι, smul_smul, mul_comm]

@[simp] theorem twist_twist (c d c' d' : ℂ) (x : Ext E) :
    twist c d (twist c' d' x) = twist (c * c') (d * d') x :=
  DFunLike.congr_fun (twist_comp ..) x

theorem twist_comm (c d c' d' : ℂ) (x : Ext E) :
    twist c d (twist c' d' x) = twist c' d' (twist c d x) := by simp [mul_comm]

@[simp] theorem aug_twist (c d : ℂ) (x : Ext E) : aug (twist c d x) = aug x := aug_map ..

theorem scale_twist (a c d : ℂ) (x : Ext E) :
    scale a (twist c d x) = twist c d (scale a x) := scale_map ..

theorem sign_twist (c d : ℂ) (x : Ext E) :
    sign (twist c d x) = twist c d (sign x) := sign_map ..

theorem proj_twist (n : ℤ) (c d : ℂ) (x : Ext E) :
    proj n (twist c d x) = twist c d (proj n x) := proj_map ..

theorem bar_twist (c d : ℂ) (x : Ext E) :
    bar (twist c d x) = twist (conj d) (conj c) (bar x) := by
  induction x using induction <;> simp_all [twist_ι, Cov.plus_bar, Cov.minus_bar, add_comm]

theorem twist_pull {g : E →L[ℝ] F} (hg : IsPlus g) (c d : ℂ) (x : Ext F) :
    twist c d (pull g x) = pull g (twist c d x) :=
  DFunLike.congr_fun (show (twist c d).comp (pull g) = (pull g).comp (twist c d) by
    ext; simp [twist_ι, hg.plus_pre, hg.minus_pre]) x

theorem twist_pull_minus {g : E →L[ℝ] F} (hg : IsMinus g) (c d : ℂ) (x : Ext F) :
    twist c d (pull g x) = pull g (twist d c x) :=
  DFunLike.congr_fun (show (twist c d).comp (pull g) = (pull g).comp (twist d c) by
    ext; simp [twist_ι, hg.plus_pre, hg.minus_pre, add_comm]) x

theorem twist_conj_eq_pull {c : ℂ} {g : E →L[ℝ] E} (hg : ∀ x, g x = c • x) :
    twist c (conj c) = pull g := by
  refine hom_ext fun ℓ => ?_
  rw [twist_ι, ← map_smul ι, ← map_smul ι, ← map_add, pull_ι, ι_inj]
  ext x
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hg, ← apply_smul]

/-- Weil operator, acting by i^(p-q). -/
@[expose] def weil : Ext E →ₐ[ℂ] Ext E := twist I (-I)

theorem weil_eq_pull {g : E →L[ℝ] E} (hg : ∀ x, g x = I • x) : weil = pull g := by
  simpa [weil] using twist_conj_eq_pull hg

theorem bar_weil (x : Ext E) : bar (weil x) = weil (bar x) := by simp [weil, bar_twist]

@[simp] theorem weil_weil (x : Ext E) : weil (weil x) = sign x := by
  simp [weil, twist_diag, sign]

/-- Holomorphic degree. -/
@[expose] def HasHDeg (x : Ext E) (p : ℤ) : Prop :=
  twist 2 1 x = (2 : ℂ) ^ p • x

/-- Bidegree (holomorphic, antiholomorphic). -/
structure HasType (x : Ext E) (p q : ℤ) : Prop where
  deg : HasDeg x (p + q)
  hdeg : HasHDeg x p

variable {x y : Ext E} {m n p q r s : ℤ}

theorem hasHDeg_algebraMap (c : ℂ) : HasHDeg (algebraMap ℂ (Ext E) c) 0 := by simp [HasHDeg]

@[simp] theorem hasHDeg_zero (n : ℤ) : HasHDeg (0 : Ext E) n := by simp [HasHDeg]
theorem hasHDeg_one : HasHDeg (1 : Ext E) 0 := by simp [HasHDeg]

theorem HasHDeg.add (hx : HasHDeg x n) (hy : HasHDeg y n) : HasHDeg (x + y) n := by
  unfold HasHDeg at *
  rw [map_add, hx, hy, smul_add]

theorem HasHDeg.neg (hx : HasHDeg x n) : HasHDeg (-x) n := by
  unfold HasHDeg at *
  rw [map_neg, hx, smul_neg]

theorem HasHDeg.sub (hx : HasHDeg x n) (hy : HasHDeg y n) : HasHDeg (x - y) n :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem HasHDeg.smul (hx : HasHDeg x n) (c : ℂ) : HasHDeg (c • x) n := by
  unfold HasHDeg at *
  rw [map_smul, hx, smul_comm]

theorem HasHDeg.mul (hx : HasHDeg x m) (hy : HasHDeg y n) : HasHDeg (x * y) (m+n) := by
  unfold HasHDeg at *
  rw [map_mul, hx, hy, smul_mul_smul_comm, zpow_add₀ (by norm_num)]

theorem HasHDeg.pow (hx : HasHDeg x n) (k : ℕ) : HasHDeg (x^k) (k * n) := by
  induction k with
  | zero => simpa using (hasHDeg_one (E := E))
  | succ k h =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact h.mul hx

theorem HasDeg.twist (hx : HasDeg x n) (c d : ℂ) : HasDeg (twist c d x) n := by
  unfold HasDeg at *
  rw [scale_twist, hx, map_smul]

theorem HasHDeg.twist (hx : HasHDeg x p) (c d : ℂ) : HasHDeg (twist c d x) p := by
  unfold HasHDeg at *
  rw [twist_comm, hx, map_smul]

theorem HasHDeg.scale (hx : HasHDeg x p) (c : ℂ) : HasHDeg (scale c x) p := by
  rw [← twist_diag]
  exact hx.twist _ _

theorem HasHDeg.sign (hx : HasHDeg x p) : HasHDeg (sign x) p := hx.scale _

@[expose] def hpiece (n : ℤ) : Submodule ℂ (Ext E) where
  carrier := {x | HasHDeg x n}
  add_mem' := HasHDeg.add
  smul_mem' c _ h := HasHDeg.smul h c
  zero_mem' := hasHDeg_zero _

@[simp] theorem mem_hpiece : x ∈ hpiece n ↔ HasHDeg x n := Iff.rfl

theorem hasHDeg_sum {I : Type*} {s : Finset I} {f : I → Ext E} (h : ∀ i ∈ s, HasHDeg (f i) n) :
    HasHDeg (∑ i ∈ s, f i) n := (hpiece n).sum_mem h

theorem hasType_iff : HasType x p q ↔ HasDeg x (p+q) ∧ HasHDeg x p :=
  ⟨fun h => ⟨h.deg,h.hdeg⟩, fun h => ⟨h.1,h.2⟩⟩

theorem HasDeg.type (hx : HasDeg x n) (hp : HasHDeg x p) : HasType x p (n-p) :=
  ⟨by rwa [add_sub_cancel],hp⟩

@[simp] theorem hasType_zero (p q : ℤ) : HasType (0 : Ext E) p q := ⟨hasDeg_zero _, hasHDeg_zero _⟩
theorem hasType_one : HasType (1 : Ext E) 0 0 := ⟨hasDeg_one, hasHDeg_one⟩
theorem hasType_algebraMap (c : ℂ) : HasType (algebraMap ℂ (Ext E) c) 0 0 :=
  ⟨hasDeg_algebraMap _, hasHDeg_algebraMap _⟩

theorem HasType.add (hx : HasType x p q) (hy : HasType y p q) : HasType (x + y) p q :=
  ⟨hx.deg.add hy.deg, hx.hdeg.add hy.hdeg⟩

theorem HasType.neg (hx : HasType x p q) : HasType (-x) p q :=
  ⟨hx.deg.neg, hx.hdeg.neg⟩

theorem HasType.sub (hx : HasType x p q) (hy : HasType y p q) : HasType (x - y) p q :=
  ⟨hx.deg.sub hy.deg, hx.hdeg.sub hy.hdeg⟩

theorem HasType.smul (hx : HasType x p q) (c : ℂ) : HasType (c • x) p q :=
  ⟨hx.deg.smul _, hx.hdeg.smul _⟩

theorem HasType.twist (hx : HasType x p q) (c d : ℂ) : HasType (twist c d x) p q :=
  ⟨hx.deg.twist _ _, hx.hdeg.twist _ _⟩

theorem HasType.scale (hx : HasType x p q) (c : ℂ) : HasType (scale c x) p q :=
  ⟨hx.deg.scale _, hx.hdeg.scale _⟩

theorem HasType.sign (hx : HasType x p q) : HasType (sign x) p q :=
  ⟨hx.deg.sign, hx.hdeg.sign⟩

theorem HasType.mul (hx : HasType x p q) (hy : HasType y r s) :
    HasType (x * y) (p+r) (q+s) :=
  ⟨by rw [add_add_add_comm]; exact hx.deg.mul hy.deg, hx.hdeg.mul hy.hdeg⟩

theorem HasType.pow (hx : HasType x p q) (k : ℕ) : HasType (x^k) (k * p) (k * q) :=
  ⟨by rw [← mul_add]; exact hx.deg.pow k, hx.hdeg.pow k⟩

@[expose] def bipiece (p q : ℤ) : Submodule ℂ (Ext E) where
  carrier := {x | HasType x p q}
  add_mem' := HasType.add
  smul_mem' c _ h := HasType.smul h c
  zero_mem' := hasType_zero _ _

@[simp] theorem mem_bipiece : x ∈ bipiece p q ↔ HasType x p q := Iff.rfl

theorem hasType_sum {J : Type*} {s : Finset J} {f : J → Ext E} (h : ∀ i ∈ s, HasType (f i) p q) :
    HasType (∑ i ∈ s, f i) p q := (bipiece p q).sum_mem h

theorem HasDeg.type_zero (hx : HasDeg x 0) : HasType x 0 0 := by
  rw [← hx.algebraMap_aug]; exact hasType_algebraMap _

theorem HasHDeg.pull (hx : HasHDeg x p) {g : F →L[ℝ] E} (hg : IsPlus g) :
    HasHDeg (pull g x) p := by
  unfold HasHDeg at *
  rw [twist_pull hg, hx, map_smul]

theorem HasType.pull (hx : HasType x p q) {g : F →L[ℝ] E} (hg : IsPlus g) :
    HasType (pull g x) p q := ⟨hx.deg.pull g, hx.hdeg.pull hg⟩

theorem hasType_ι_plus {ℓ : Cov E} (h : IsPlus ℓ) : HasType (ι ℓ) 1 0 :=
  ⟨hasDeg_ι _, by simp [HasHDeg, twist_ι_plus h]⟩

theorem hasType_ι_minus {ℓ : Cov E} (h : IsMinus ℓ) : HasType (ι ℓ) 0 1 :=
  ⟨hasDeg_ι _, by simp [HasHDeg, twist_ι_minus h]⟩

theorem hasType_dz {J : Type*} (b : Basis J ℂ E) (i : J) :
    HasType (ι (Cov.dz b i)) 1 0 := hasType_ι_plus (Cov.isPlus_dz b i)

theorem hasType_bar_dz {J : Type*} (b : Basis J ℂ E) (i : J) :
    HasType (ι (Cov.bar (Cov.dz b i))) 0 1 := hasType_ι_minus (Cov.isMinus_bar_dz b i)

/-- Reduce to pure elements. -/
@[elab_as_elim] theorem pure_induction {P : Ext E → Prop}
    (add : ∀ x y, P x → P y → P (x + y))
    (pure : ∀ p q x, HasType x p q → P x) (x : Ext E) : P x := by
  induction x using left_induction generalizing P with
  | algebraMap => exact pure 0 0 _ (hasType_algebraMap _)
  | add x y hx hy => exact add x y (hx add pure) (hy add pure)
  | ι_mul ℓ x hx =>
    refine hx (P := fun x => P (ι ℓ * x)) ?_ ?_
    · intro x y hx hy
      rw [mul_add]; exact add _ _ hx hy
    · intro p q x hx
      rw [← plus_add_minus ℓ, map_add, add_mul]
      exact add _ _ (pure _ _ _ ((hasType_ι_plus (isPlus_plus ℓ)).mul hx))
        (pure _ _ _ ((hasType_ι_minus (isMinus_minus ℓ)).mul hx))

@[elab_as_elim] theorem hdeg_induction {P : Ext E → Prop}
    (add : ∀ x y, P x → P y → P (x + y))
    (hom : ∀ p x, HasHDeg x p → P x) (x : Ext E) : P x :=
  pure_induction add (fun p _ x h => hom p x h.hdeg) x

/-- Homogeneous component of holomorphic degree `n`. -/
def hproj (n : ℤ) : Ext E →ₗ[ℂ] Ext E := weightProj (twist 2 1).toLinearMap n

theorem hasHDeg_hproj (n : ℤ) (x : Ext E) : HasHDeg (hproj n x) n :=
  weightProj_eigen (twist 2 1).toLinearMap n x

theorem HasHDeg.hproj_eq (hx : HasHDeg x m) (n : ℤ) :
    hproj n x = if n = m then x else 0 :=
  weightProj_of_eigen (T := (Ext.twist 2 1).toLinearMap) hx n

theorem HasHDeg.hproj_self (hx : HasHDeg x n) : hproj n x = x := by rw [hx.hproj_eq, ite_eq_left rfl]

theorem hproj_eq_self_iff : hproj n x = x ↔ HasHDeg x n :=
  ⟨fun h => h ▸ hasHDeg_hproj n x, fun h => h.hproj_self⟩

theorem hproj_hproj (m n : ℤ) (x : Ext E) :
    hproj m (hproj n x) = if m = n then hproj n x else 0 :=
  (hasHDeg_hproj _ _).hproj_eq _

theorem HasHDeg.unique (hx : HasHDeg x m) (hy : HasHDeg x n) (h : x ≠ 0) : m = n := by
  by_contra ne
  exact h (hx.hproj_self.symm.trans <| (hy.hproj_eq m).trans (ite_eq_right ne))

theorem HasType.unique (hx : HasType x p q) (hy : HasType x r s) (h : x ≠ 0) :
    p = r ∧ q = s := by
  have := hx.hdeg.unique hy.hdeg h
  have := hx.deg.unique hy.deg h
  omega

theorem HasHDeg.hproj_mul_right (hx : HasHDeg x n) (m : ℤ) (y : Ext E) :
    hproj m (x * y) = x * hproj (m-n) y := by
  induction y using hdeg_induction with
  | add => simp_all [mul_add]
  | hom k y hy =>
    rw [(hx.mul hy).hproj_eq, hy.hproj_eq]
    simp only [show m-n=k ↔ m=n+k by omega]
    split <;> simp

theorem HasHDeg.hproj_mul_left (hy : HasHDeg y n) (m : ℤ) (x : Ext E) :
    hproj m (x * y) = hproj (m-n) x * y := by
  induction x using hdeg_induction with
  | add => simp_all [add_mul]
  | hom k x hx =>
    rw [(hx.mul hy).hproj_eq, hx.hproj_eq]
    simp only [sub_eq_iff_eq_add]
    split <;> simp

theorem hproj_map_additive {f : Ext E → Ext F}
    (hadd : ∀ x y, f (x+y) = f x + f y)
    (h : ∀ p x, HasHDeg x p → HasHDeg (f x) p)
    (p : ℤ) (x : Ext E) : hproj p (f x) = f (hproj p x) := by
  have h0 : f 0 = 0 := by simpa using (hadd 0 0).symm
  induction x using hdeg_induction with
  | add => simp_all
  | hom q x hx => rw [(h q x hx).hproj_eq, hx.hproj_eq]; split <;> simp [h0]

theorem hproj_pull {g : E →L[ℝ] F} (hg : IsPlus g) (p : ℤ) (x : Ext F) :
    hproj p (pull g x) = pull g (hproj p x) :=
  hproj_map_additive (map_add _) (fun _ _ h => h.pull hg) ..

theorem hproj_twist (p : ℤ) (c d : ℂ) (x : Ext E) :
    hproj p (twist c d x) = twist c d (hproj p x) :=
  hproj_map_additive (map_add _) (fun _ _ h => h.twist c d) ..

theorem hproj_scale (p : ℤ) (c : ℂ) (x : Ext E) :
    hproj p (scale c x) = scale c (hproj p x) := by rw [← twist_diag, hproj_twist]

theorem hproj_sign (p : ℤ) (x : Ext E) : hproj p (sign x) = sign (hproj p x) := hproj_scale ..

theorem HasHDeg.proj (hx : HasHDeg x p) (n : ℤ) : HasHDeg (proj n x) p := by
  unfold HasHDeg at *
  rw [← proj_twist, hx, map_smul]

theorem proj_hproj (n p : ℤ) (x : Ext E) :
    proj n (hproj p x) = hproj p (proj n x) :=
  (hproj_map_additive (map_add _) (fun _ _ h => h.proj n) ..).symm

theorem HasDeg.hproj (hx : HasDeg x n) (p : ℤ) : HasDeg (hproj p x) n := by
  rw [← proj_eq_self_iff, proj_hproj, hx.proj_self]

theorem HasDeg.type_hproj (hx : HasDeg x n) (p : ℤ) : HasType (Ext.hproj p x) p (n-p) :=
  (hx.hproj p).type (hasHDeg_hproj ..)

/-- Bidegree projection. -/
@[expose] def biproj (p q : ℤ) : Ext E →ₗ[ℂ] Ext E := (hproj p).comp (proj (p+q))

theorem biproj_apply (p q : ℤ) (x : Ext E) : biproj p q x = hproj p (proj (p+q) x) := by rfl

theorem hasType_biproj (p q : ℤ) (x : Ext E) : HasType (biproj p q x) p q :=
  ⟨(hasDeg_proj ..).hproj p, hasHDeg_hproj ..⟩

theorem HasType.biproj_eq (hx : HasType x p q) (r s : ℤ) :
    biproj r s x = if r = p ∧ s = q then x else 0 := by
  rw [biproj_apply, hx.deg.proj_eq]
  split
  · rw [hx.hdeg.hproj_eq]
    simp only [show (r=p ∧ s=q) ↔ r=p by omega]
  · rw [map_zero, ite_eq_right (by omega)]

theorem HasType.biproj_self (hx : HasType x p q) : biproj p q x = x := by
  rw [hx.biproj_eq, ite_eq_left ⟨rfl,rfl⟩]

theorem biproj_eq_self_iff : biproj p q x = x ↔ HasType x p q :=
  ⟨fun h => h ▸ hasType_biproj p q x, HasType.biproj_self⟩

theorem HasType.biproj_mul_right (hx : HasType x p q) (r s : ℤ) (y : Ext E) :
    biproj r s (x * y) = x * biproj (r-p) (s-q) y := by
  rw [biproj_apply, hx.deg.proj_mul_right, hx.hdeg.hproj_mul_right,
    add_sub_add_comm, biproj_apply]

theorem HasType.biproj_mul_left (hy : HasType y p q) (r s : ℤ) (x : Ext E) :
    biproj r s (x * y) = biproj (r-p) (s-q) x * y := by
  rw [biproj_apply, hy.deg.proj_mul_left, hy.hdeg.hproj_mul_left,
    add_sub_add_comm, biproj_apply]

theorem biproj_twist (p q : ℤ) (c d : ℂ) (x : Ext E) :
    biproj p q (twist c d x) = twist c d (biproj p q x) := by
  simp [biproj_apply, proj_twist, hproj_twist]

theorem biproj_pull {g : E →L[ℝ] F} (hg : IsPlus g) (p q : ℤ) (x : Ext F) :
    biproj p q (pull g x) = pull g (biproj p q x) := by
  simp [biproj_apply, proj_pull, hproj_pull hg]

end Ext
end OAI.NumberTheory.Transcendence.Analytic
