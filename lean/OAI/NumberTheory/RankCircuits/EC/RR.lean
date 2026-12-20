module
public import OAI.NumberTheory.RankCircuits.EC.Factor

/-!
# Unary Riemann–Roch and pencil trick
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Function Module

namespace Theta

variable (T : Theta) {d : ℤ}

def sample (d : ℤ) (z : Z) {ι : Type*} (u : ι → Z) :
    T.space d z →ₗ[ℂ] (ι → ℂ) where
  toFun f i := f.val (u i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sample_apply {z} {ι : Type*} {u : ι → Z} (f : T.space d z) (i) :
    T.sample d z u f i = f.val (u i) := rfl

instance (d z) : FiniteDimensional ℂ (T.space d z) := by
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq Pt (d.toNat+1)
  refine FiniteDimensional.of_injective (T.sample d z (fun p : s ↦ p.val.up)) ?_
  intro f g h
  exact Subtype.ext ((space_sec f).ext_finset (space_sec g) s (by omega)
    (fun p hp ↦ ⟨p.up, pr_up p, congrFun h ⟨p,hp⟩⟩))

lemma exists_sample (n : ℕ) (z : Z) (hz : n = 0 → pr z ≠ 0)
    (P : Z → Prop) (hP : ∀ᶠ x in generic, P x) :
    ∃ u : Fin n → Z, Bijective (T.sample n z u) ∧ ∀ i, P (u i) := by
  induction n generalizing z P with
  | zero =>
    rw [Nat.cast_zero]
    refine ⟨Fin.elim0, ⟨?_,fun _ ↦ ⟨0, Subsingleton.elim ..⟩⟩, fun i ↦ i.elim0⟩
    intro f g _
    exact Subtype.ext (funext fun x ↦
      ((space_sec f).zero_of_nonperiod (hz rfl) x).trans
        ((space_sec g).zero_of_nonperiod (hz rfl) x).symm)
  | succ n ih =>
    obtain ⟨a,ha,haz,ha0⟩ := (hP.and ((generic_psi_ne T z).and (generic_psi_ne T 0))).exists
    have nw : pr (z - -a) ≠ 0 := by
      rw [sub_neg_eq_add,add_comm,map_add]
      exact (T.psi_eq_zero z a).not.mp haz
    obtain ⟨u,⟨inj,surj⟩,hu⟩ := ih (z - -a) (fun _ ↦ nw)
      (fun x ↦ P x ∧ T.psi (-a) x ≠ 0) (hP.and (generic_psi_ne T (-a)))
    refine ⟨Fin.cons a u, ⟨?_,?_⟩, Fin.cases (by simpa) (fun i ↦ by simpa using (hu i).1)⟩

    · rw [injective_iff_map_eq_zero]
      intro f hf
      obtain ⟨v,hv,eq⟩ := (space_sec f).divide_psi (a := -a)
        (by simpa only [sample_apply, Fin.cons_zero, Pi.zero_apply, neg_neg] using congrFun hf 0)
      rw [Nat.cast_succ,add_sub_cancel_right] at hv
      have e : (⟨v,hv⟩ : T.space n (z - -a)) = 0 := by
        apply inj; rw [map_zero]; funext i
        exact (mul_eq_zero_iff_left (hu i).2).mp (by
          simpa only [sample_apply,Fin.cons_succ,eq,Pi.zero_apply] using congrFun hf i.succ)
      exact Subtype.ext (funext fun x ↦ by
        rw [eq, show v x = 0 from congrFun (congrArg Subtype.val e) x,mul_zero]; rfl)
    · intro c
      let h := fun x ↦ T.psi 0 x ^ n * T.psi z x
      let g := fun x ↦ c 0 / h a * h x
      have hg : T.Sec (n+1:ℕ) z g :=
        ((((T.sec_psi 0).pow n).mul (T.sec_psi z)).const_mul _).adjust (by simp) (by simp)
      have g0 : g a = c 0 := div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero n ha0) haz)
      obtain ⟨v,hv⟩ := surj fun i ↦ (c i.succ - g (u i)) / T.psi (-a) (u i)
      refine ⟨⟨fun x ↦ v.val x * T.psi (-a) x + g x,
        ((((space_sec v).mul (T.sec_psi _)).adjust (by simp) (by abel)).add hg)⟩, ?_⟩

      funext i; rw [sample_apply]
      dsimp only
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,g0,show T.psi (-a) a = 0 by simp,mul_zero,zero_add]
      | succ i =>
        rw [Fin.cons_succ, ←sample_apply T v i,hv]
        dsimp only
        rw [div_mul_cancel₀ _ (hu i).2,sub_add_cancel]

lemma exists_sample' (z : Z) (hd : 0 ≤ d) (hz : d = 0 → pr z ≠ 0) :
    ∃ u : Fin d.toNat → Z, Bijective (T.sample d z u) := by
  obtain ⟨u,hu,_⟩ := T.exists_sample d.toNat z (fun _ ↦ hz (by omega)) (fun _ ↦ True)
    (Eventually.of_forall fun _ ↦ trivial)
  rw [Int.toNat_of_nonneg hd] at hu
  exact ⟨_,hu⟩

lemma finrank_space (z : Z) (hd : 0 ≤ d) (hz : d = 0 → pr z ≠ 0) :
    (finrank ℂ (T.space d z) : ℤ) = d := by
  obtain ⟨u,hu⟩ := T.exists_sample' z hd hz
  rw [(LinearEquiv.ofBijective _ hu).finrank_eq]
  simp [hd]

lemma rr (z : Z) (hd : 0 < d) : (finrank ℂ (T.space d z) : ℤ) = d :=
  T.finrank_space z hd.le (by omega)

lemma interpolation (z : Z) (hd : 0 < d) :
    ∃ (u : Fin d.toNat → Z) (b : Fin d.toNat → Z → ℂ),
      (∀ i, T.Sec d z (b i)) ∧ ∀ f, T.Sec d z f → ∀ x, f x = ∑ i, f (u i) * b i x := by
  obtain ⟨u,hu⟩ := T.exists_sample' z hd.le (by omega)
  let e := LinearEquiv.ofBijective _ hu
  let b := fun i ↦ e.symm (Pi.single i 1)
  refine ⟨u, fun i ↦ (b i).val, fun i ↦ space_sec _, fun f hf x ↦ ?_⟩
  have h : (⟨f,hf⟩ : T.space d z) = ∑ i, f (u i) • b i := by
    apply e.injective
    simp only [b, map_sum, map_smul, e.apply_symm_apply, ←Pi.single_smul,
      smul_eq_mul,mul_one,Finset.univ_sum_single]
    rfl
  simpa [Submodule.coe_sum,Finset.sum_apply] using congrArg (fun a ↦ a.val x) h

variable {T} {e : ℤ} {z w : Z} {s t f : Z → ℂ}

def multiply (hs : T.Sec d z s) {j : ℤ} {u : Z} (hd : d+e = j) (hz : z+w = u) :
    T.space e w →ₗ[ℂ] T.space j u where
  toFun a := ⟨_,(hs.mul (space_sec a)).adjust hd hz⟩
  map_add' _ _ := Subtype.ext <| funext fun x ↦ mul_add (s x) _ _
  map_smul' c _ := Subtype.ext <| funext fun x ↦ mul_left_comm (s x) c _

/-- Base point free pencil trick. -/
lemma pencil_trick (hs : T.Sec d z s) (ht : T.Sec d z t)
    (cover : ∀ x, s x ≠ 0 ∨ t x ≠ 0) (hd : 0 < d)
    (he : d ≤ e) (hne : e = d → pr w ≠ pr z)
    (hf : T.Sec (d+e) (z+w) f) :
    ∃ a b, T.Sec e w a ∧ T.Sec e w b ∧ ∀ x, f x = s x * a x + t x * b x := by
  let row : (T.space e w × T.space e w) →ₗ[ℂ] T.space (d+e) (z+w) :=
    (multiply hs rfl rfl).coprod (multiply ht rfl rfl)
  let col : T.space (e-d) (w-z) →ₗ[ℂ] (T.space e w × T.space e w) :=
    (multiply ht (add_sub_cancel ..) (add_sub_cancel ..)).prod
      (-multiply hs (add_sub_cancel ..) (add_sub_cancel ..))
  have le : LinearMap.ker row ≤ LinearMap.range col := by
    rintro ⟨a,b⟩ hab
    rw [LinearMap.mem_ker] at hab
    have eq (x) : s x * a.val x + t x * b.val x = 0 :=
      congrArg (fun y ↦ y.val x) hab
    let g : Bool → Z → ℂ := fun i ↦ if i then s else t
    let h : Bool → Z → ℂ := fun i ↦ if i then (fun x ↦ -b.val x) else a.val

    have hg : ∀ i, T.Sec d z (g i) := by rintro (_|_); exact ht; exact hs
    have hh : ∀ i, T.Sec (e-d+d) (w-z+z) (h i) := by
      rw [sub_add_cancel,sub_add_cancel]
      rintro (_|_)
      · exact space_sec a
      · exact (space_sec b).neg
    have compat : ∀ i j x, h i x * g j x = h j x * g i x := by
      rintro (_|_) (_|_) x <;> simp [h,g]
      · linear_combination eq x
      · linear_combination -eq x
    obtain ⟨v,hv,ev⟩ := sec_glue hg hh compat fun x ↦
      (cover x).elim (fun hx ↦ ⟨true,hx⟩) (fun hx ↦ ⟨false,hx⟩)
    refine ⟨⟨v,hv⟩, Prod.ext (Subtype.ext (funext fun x ↦ ?_)) (Subtype.ext (funext fun x ↦ ?_))⟩
    · exact (mul_comm (t x) (v x)).trans (ev false x).symm
    · change -(s x * v x) = b.val x
      rw [neg_eq_iff_eq_neg, mul_comm]
      exact (ev true x).symm

  have surj : Surjective row := by
    rw [←LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq (row.range.finrank_le.antisymm ?_)
    have h0 := (Submodule.finrank_mono le).trans col.finrank_range_le
    have h1 := row.finrank_range_add_finrank_ker
    rw [finrank_prod] at h1
    have h2 := T.finrank_space (w-z) (sub_nonneg.mpr he) fun h ↦ by
      rw [map_sub]
      exact sub_ne_zero.mpr (hne (by omega))
    have h3 := T.rr w (hd.trans_le he)
    have h4 := T.rr (z+w) (show 0 < d+e by omega)
    omega
  obtain ⟨⟨a,b⟩,e⟩ := surj ⟨f,hf⟩
  exact ⟨_,_,space_sec a, space_sec b, fun x ↦ congrArg (fun y ↦ y.val x) e.symm⟩

end Theta
end OAI.NumberTheory.RankCircuits.EC
