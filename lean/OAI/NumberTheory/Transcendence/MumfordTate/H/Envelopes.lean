module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsCategory
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.MumfordTate.E.Orbit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

open Groups Matrix Function Arith.Local

variable {K : IntermediateField ℚ ℂ} {P : Pred K} {ℓ : Nat.Primes}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m}

/-- Containment in a linear space extends from ρ to the whole group. -/
lemma Good.group_in (h : Good P) (hx : P X) (S : Submodule ℂ (Matrix n n ℂ))
    (ℓ) (hS : ∀ σ, (X.rho ℓ σ).val ∈ S) {g} (hg : g ∈ X.group) : g.val ∈ S := by
  rw [← (h.compare hx).etGroup_eq ℓ] at hg
  exact (h.etale hx).etGroup_subset
    ((zClosed_mat_subspace S).preimage regular_units_val) hS hg

namespace Observable

/-- Observation map/dynamics. -/
def observe (X : Sys K n) (u : Matrix Unit n ℂ) (ℓ : Nat.Primes) :
    (n → ℂ) →ₗ[ℂ] GK K → ℂ :=
  LinearMap.pi fun σ =>
    (LinearMap.proj ()).comp (u * (X.rho ℓ σ).val).mulVecLin

lemma observe_apply (X : Sys K n) (u ℓ x σ) :
    observe X u ℓ x σ = ((u * (X.rho ℓ σ).val) *ᵥ x) () := rfl

variable {u : Matrix Unit n ℂ} {v : Matrix Unit m ℂ}

lemma mem_ker {x} :
    x ∈ (observe X u ℓ).ker ↔ ∀ σ, (u * (X.rho ℓ σ).val) *ᵥ x = 0 :=
  ⟨fun hx σ => funext fun _ => congrFun (LinearMap.mem_ker.mp hx) σ,
    fun hx => LinearMap.mem_ker.mpr (funext fun σ => congrFun (hx σ) ())⟩

lemma natural {f : Matrix m n ℂ} (hf : X.IsHom Y f) (he : v * f = u) (ℓ x) :
    observe Y v ℓ (f *ᵥ x) = observe X u ℓ x := by
  ext
  rw [observe_apply, observe_apply, ← he, mulVec_mulVec, Matrix.mul_assoc,
    ← hf.rho_comm, Matrix.mul_assoc]

lemma ker_group (h : Good P) (hx : P X) {x} (h0 : x ∈ (observe X u ℓ).ker)
    {g} (hg : g ∈ X.group) : (u * g.val) *ᵥ x = 0 := by
  let φ : Matrix n n ℂ →ₗ[ℂ] Unit → ℂ :=
    { toFun := fun A => (u * A) *ᵥ x
      map_add' := by simp [Matrix.mul_add, add_mulVec]
      map_smul' := by simp [smul_mulVec] }
  exact h.group_in hx φ.ker ℓ (mem_ker.mp h0) hg

lemma subobject (h : Good P) (hx : P X) (hu : IsRationalPoint ℚ u)
    (ℓ : Nat.Primes) : X.IsSub (observe X u ℓ).ker := by
  apply (h.compare hx).isSub_of_et ℓ
  · intro σ hσ x h0
    refine mem_ker.mpr fun g => ?_
    have e := congrArg (twist σ) (ker_group h hx h0
      (X.definedOver_group _ hσ.symm (X.rho_mem_group ℓ g)))
    rw [twist_matrix_mulVec, twist_matrix_mul, hu _ hσ] at e
    change (u * twist σ (twist σ.symm (X.rho ℓ g).val)) *ᵥ twist σ x = twist σ 0 at e
    simpa using e
  · intro g x h0
    refine mem_ker.mpr fun g' => ?_
    rw [mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul, ← (h.etale hx).map_mul]
    exact mem_ker.mp h0 _

variable {U : Submodule ℂ (GK K → ℂ)}

/-- Observable object. -/
structure Pair (P : Pred K) (ℓ : Nat.Primes) (U : Submodule ℂ (GK K → ℂ)) where
  idx : FI
  obj : Sys K idx
  row : Matrix Unit idx ℂ
  mem : Restricted P ℓ U obj
  rat : IsRationalPoint ℚ row
  inj : Injective (observe obj row ℓ)

lemma quotient (h : Good P) (hx : Restricted P ℓ U X) (hu : IsRationalPoint ℚ u) :
    ∃ (B : Pair P ℓ U) (f : Matrix B.idx n ℂ), X.IsHom B.obj f ∧ B.row * f = u := by
  obtain ⟨b, Z, f, hf, hs, hk⟩ := (subobject h hx.1 hu ℓ).exists_epi
  have le : f.mulVecLin.ker ≤ u.mulVecLin.ker := by
    rw [hk]
    intro x h0
    have := mem_ker.mp h0 1
    rw [(h.etale hx.1).map_one, Units.val_one, Matrix.mul_one] at this
    exact this
  obtain ⟨v, he⟩ := mat_ker_desc hs le
  have hZ := hx.subquotient h.toTensorClosed (.of_epi hf hs)
  have hv := hf.rat.mat_cancel_right hs (show IsRationalPoint ℚ (v * f) by rwa [he])
  refine ⟨⟨b, Z, v, hZ, hv, ?_⟩, f, hf, he⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  rw [natural hf he] at hy
  exact LinearMap.mem_ker.mp (hk.ge hy)

variable (A : Pair P ℓ U)

lemma Pair.bound [FiniteDimensional ℂ U] : Fintype.card A.idx ≤ Module.finrank ℂ U := by
  have sub (x) : observe A.obj A.row ℓ x ∈ U :=
    A.mem.sand_mem A.row (of (fun i (_ : Unit) => x i)) () ()
  have hinj : Injective ((observe A.obj A.row ℓ).codRestrict U sub) :=
    fun _ _ he => A.inj (congrArg Subtype.val he)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

def Pair.Maximal : Prop := ∀ B : Pair P ℓ U, Fintype.card B.idx ≤ Fintype.card A.idx

lemma Pair.lift (h : Good P) (hmax : A.Maximal) (hx : Restricted P ℓ U X)
    (u : Matrix Unit n ℂ) (hu : IsRationalPoint ℚ u) :
    ∃ f, X.IsHom A.obj f ∧ A.row * f = u := by
  obtain ⟨B, f, hf, he⟩ :=
    quotient h (A.mem.sum h.toTensorClosed hx) (A.rat.fromCols hu)
  let l := f * matInl _ _ _
  have hl : A.obj.IsHom B.obj l := hf.comp (A.obj.isHom_matInl X)
  have el : B.row * l = A.row := by
    unfold l; rw [← Matrix.mul_assoc, he, cols_mul_matInl]
  have hinj : Injective l.mulVecLin := by
    intro x y heq
    change l *ᵥ x = l *ᵥ y at heq
    apply A.inj
    rw [← natural hl el, ← natural hl el, heq]
  have hs : Surjective l.mulVecLin := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj
    refine (LinearMap.finrank_le_finrank_of_injective hinj).antisymm ?_
    simpa using hmax B
  obtain ⟨q, hq, -, heq⟩ := hl.exists_inverse ⟨hinj, hs⟩
  refine ⟨_, hq.comp (hf.comp (A.obj.isHom_matInr X)), ?_⟩
  rw [← el, Matrix.mul_assoc, ← Matrix.mul_assoc l, heq, Matrix.one_mul,
      ← Matrix.mul_assoc, he, cols_mul_matInr]

lemma maximal (h : Good P) [FiniteDimensional ℂ U] :
    ∃ A : Pair P ℓ U, A.Maximal := by
  let A₀ : Pair P ℓ U :=
    { idx := .of Empty
      obj := RSys.trivialSys K (RI K) Empty
      row := 0
      mem := Restricted.empty h.toTensorClosed _
      rat := isRationalPoint_zero
      inj := fun _ _ _ => Subsingleton.elim _ _ }
  let s := Set.range fun A : Pair P ℓ U => Fintype.card A.idx
  have hfin : s.Finite := (Set.finite_Iic (Module.finrank ℂ U)).subset (by
    rintro _ ⟨A, rfl⟩; exact A.bound)
  have sne : hfin.toFinset.Nonempty :=
    ⟨_, hfin.mem_toFinset.mpr (Set.mem_range_self A₀)⟩
  obtain ⟨A, hA⟩ := hfin.mem_toFinset.mp (Finset.max'_mem _ sne)
  exact ⟨A, fun B => hA.ge.trans' (Finset.le_max' _ _ (hfin.mem_toFinset.mpr ⟨B, rfl⟩))⟩

lemma maximal_Z (h : Good P) [FiniteDimensional ℂ U] :
    ∃ A : Pair P ℓ U, A.Maximal ∧ A.obj.ZFrame := by
  obtain ⟨A, hA⟩ := maximal (ℓ := ℓ) (U := U) h
  obtain ⟨Y, he, -, hz⟩ := h.exists_Z A.mem.1
  obtain ⟨f, hf, hb⟩ := he.symm
  have hobs : Injective (observe Y (A.row * f) ℓ) := by
    intro x y hxy
    exact hb.1 (A.inj (by rw [natural hf (v := A.row) rfl, natural hf (v := A.row) rfl, hxy]))
  exact ⟨⟨A.idx, Y, _, A.mem.iso h.toTensorClosed he, A.rat.mat_mul hf.rat, hobs⟩, hA, hz⟩

def Pair.scale (c : ℂ) (hc : c ≠ 0) (hr : IsRationalPoint ℚ c) : Pair P ℓ U :=
  { A with
    row := c • A.row
    rat := hr.csmul A.rat
    inj := by
      intro x y he
      refine A.inj (funext fun σ => smul_right_injective ℂ hc ?_)
      simpa [observe_apply, Matrix.smul_mul, smul_mulVec] using congrFun he σ }

lemma maximal_integral (h : Good P) [FiniteDimensional ℂ U] :
    ∃ A : Pair P ℓ U, A.Maximal ∧ A.obj.ZFrame ∧
      ∃ e : A.idx → ℤ, (Int.cast ∘ e : A.idx → ℂ) = A.row () := by
  obtain ⟨A, hA, hz⟩ := maximal_Z (ℓ := ℓ) (U := U) h
  obtain ⟨d, hd, hdA⟩ := clear_int A.rat
  obtain ⟨M, hM⟩ := hdA.int_matrix
  have hr : IsRationalPoint ℚ (d : ℂ) := isRationalPoint_iff.mpr ⟨d, by simp⟩
  exact ⟨A.scale d (Int.cast_ne_zero.mpr hd) hr, hA, hz, M (), congrArg (fun m => m ()) hM⟩

/-- The dual orbit of an integral observation row spans uniformly up to
one multiplier. -/
lemma Pair.full (h : Good P) (hz : A.obj.ZFrame) (e : A.idx → ℤ)
    (he : (Int.cast ∘ e : A.idx → ℂ) = A.row ()) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ (p : Nat.Primes) (s : A.idx),
      ∃ (T : Finset (GK K)) (c : GK K → ℤ_[p]),
        ∑ σ ∈ T, stdEmbInt p.val (c σ) • (A.row * (A.obj.rho p σ).val)
          = d • single () s (1 : ℂ) := by
  have et := h.etale A.mem.1
  obtain ⟨ρ, -, hρ⟩ := (zFrame_iff_realize et.dual).mp (zFrame_dual et hz)
  obtain ⟨W, d, cert⟩ := h.orbit (h.dual A.mem.1) ρ hρ e
  let v (p σ) := (A.row * (A.obj.rho p σ).val) ()
  have hv (p σ) :
      (ρ σ⁻¹).val.map (ZHat.std p) *ᵥ (Int.cast ∘ e) = v p σ := by
    rw [← realize_val, ← hρ, RSys.dual_rho, rho_inv et, glDual_val, inv_inv, he,
      mulVec_transpose]
    rfl
  let M := W.proj.map (Int.castRingHom ℂ)
  have hM (σ) : M *ᵥ v ℓ σ = v ℓ σ := by
    refine (W.mem_over_proj _).mp (cert.upperAt (ZHat.std ℓ) ?_)
    rw [← hv]
    exact E.mem_orbitAt _ _ _ _
  have ht : Mᵀ = 1 := by
    refine mulVec_injective (funext fun x => ?_)
    rw [one_mulVec]
    refine A.inj (funext fun σ => ?_)
    change v ℓ σ ⬝ᵥ Mᵀ *ᵥ x = v ℓ σ ⬝ᵥ x
    rw [dotProduct_mulVec, vecMul_transpose, hM]
  have hm : M = 1 := by rw [← transpose_transpose M, ht, transpose_one]
  refine ⟨d, cert.d_pos.ne', fun p s => ?_⟩
  let one : A.idx → ℤ_[p] := Pi.single s 1
  have hone : one ∈ W.over ℤ_[p] := by
    apply (W.map_mem_over_iff _ (stdEmbInt_injective p.val) _).mp
    apply (W.mem_over_proj _).mpr
    rw [show W.proj.map (Int.castRingHom ℂ) = 1 from hm, one_mulVec]
  let w (σ) := ZHat.proj p ∘ ((ρ σ⁻¹).val *ᵥ (Int.cast ∘ e))
  have mem : d • one ∈ Submodule.span ℤ_[p] (Set.range w) := by
    apply E.orbitAt_le' _ (cert.proj_lower p hone)
    exact fun σ => Submodule.subset_span ⟨σ⁻¹, by simp [w]⟩
  have ww (σ j) : stdEmbInt p.val (w σ j) = (A.row * (A.obj.rho p σ).val) () j := by
    have hσ := hv p σ
    rw [E.map_orbit] at hσ
    exact congrFun hσ j
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  refine ⟨c.support, c, ?_⟩
  ext ⟨⟩ j
  have hh := congrArg (stdEmbInt p.val) (congrFun hc j)
  simpa [Finsupp.sum, ww, one, Pi.single_apply, single, eq_comm, Matrix.sum_apply,
    apply_ite (stdEmbInt _)] using hh

end Observable

open Observable

/-- Normalize by the multiplier to obtain the envelope. -/
theorem Envelopes.assemblyStep : Envelopes := by
  intro K P h ℓ U hfin
  obtain ⟨A, hA, hz, e, he⟩ := maximal_integral (ℓ := ℓ) (U := U) h
  obtain ⟨d, hd, hfull⟩ := A.full h hz e he
  have hr : IsRationalPoint ℚ ((d : ℂ)⁻¹) := isRationalPoint_iff.mpr ⟨(d : ℚ)⁻¹, by simp⟩
  have hd₀ : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let B := A.scale _ (inv_ne_zero hd₀) hr
  refine ⟨⟨B.idx, B.obj, B.row, B.rat, B.mem, B.lift h hA, fun p s => ?_⟩⟩
  obtain ⟨T, c, hc⟩ := hfull p s
  refine ⟨T, c, ?_⟩
  change A.idx.α at s
  change ∑ σ ∈ T, stdEmbInt p.val (c σ) • (((d : ℂ)⁻¹ • A.row) * (A.obj.rho p σ).val) =
    single () s 1
  simp_rw [Matrix.smul_mul, smul_comm _ (d : ℂ)⁻¹]
  rw [← Finset.smul_sum, hc, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hd₀]

end OAI.NumberTheory.Transcendence.MumfordTate.H
