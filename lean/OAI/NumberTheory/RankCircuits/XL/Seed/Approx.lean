module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Place

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Ultrametric inequality and approximation. -/

variable {K : Type} [Field K] [NumberField K]

variable {x y : K}

lemma divisor_inv (x : K) : divisor x⁻¹ = -divisor x := by
  by_cases h : x = 0
  · simp [h]
  rw [eq_neg_iff_add_eq_zero, ← divisor_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, divisor_one]

lemma divisor_div (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor (x/y) = divisor x - divisor y := by
  rw [div_eq_mul_inv, divisor_mul hx (inv_ne_zero hy), divisor_inv, sub_eq_add_neg]

lemma divisor_pow (x : K) (n : ℕ) : divisor (x^n) = n • divisor x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ,divisor_mul (pow_ne_zero _ h) h,ih,succ_nsmul]

lemma divisor_zpow (x : K) (n : ℤ) : divisor (x^n) = n • divisor x := by
  cases n with
  | ofNat n => simp [divisor_pow]
  | negSucc n => simp [divisor_pow,divisor_inv]

@[simp] lemma divisor_neg (x : K) : divisor (-x) = divisor x := by
  ext v
  have h := congrArg (fun I : D K ↦ I v)
    (congrArg divisor (neg_sq x))
  simp only [divisor_pow, Finsupp.smul_apply] at h
  simpa [nsmul_eq_mul] using h

namespace V

def Halo (v : V K) (n : ℤ) (x : K) : Prop :=
  x ≠ 0 → n ≤ divisor x v

def At (v : V K) (n : ℤ) (x : K) : Prop :=
  x ≠ 0 ∧ divisor x v = n

variable {v : V K} {m n : ℤ}

@[simp] lemma zero_halo (v : V K) (n : ℤ) : v.Halo n 0 := fun ne ↦ (ne rfl).elim
lemma self_halo (v : V K) (x : K) : v.Halo (divisor x v) x := fun _ ↦ le_rfl

lemma Halo.mono (hx : v.Halo n x) (h : m ≤ n) : v.Halo m x := fun ne ↦ h.trans (hx ne)
lemma At.halo (hx : v.At n x) : v.Halo n x := hx.2 ▸ v.self_halo x

lemma lat {I : D K} : x ∈ I.lat ↔ ∀ v : V K, v.Halo (I v) x := by
  by_cases h : x = 0
  · simp [h]
  rw [lat_iff h]
  exact ⟨fun h v _ ↦ h v, fun hx v ↦ hx v h⟩

lemma Halo.add (hx : v.Halo n x) (hy : v.Halo n y) : v.Halo n (x+y) := by
  by_cases h : x = 0
  · simpa [h]
  by_cases h' : y = 0
  · simpa [h']
  have : x+y ∈ D.lat (divisor x ⊓ divisor y) :=
    add_mem ((lat_iff h).mpr inf_le_left) ((lat_iff h').mpr inf_le_right)
  exact (lat.mp this v).mono (le_min (hx h) (hy h'))

lemma Halo.neg (hx : v.Halo n x) : v.Halo n (-x) := by simpa [Halo]
lemma Halo.sub (hx : v.Halo n x) (hy : v.Halo n y) : v.Halo n (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Halo.mul (hx : v.Halo m x) (hy : v.Halo n y) : v.Halo (m+n) (x*y) := by
  intro h
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp h
  rw [divisor_mul nx ny]
  exact add_le_add (hx nx) (hy ny)

lemma At.mul (hx : v.At m x) (hy : v.At n y) : v.At (m+n) (x*y) :=
  ⟨mul_ne_zero hx.1 hy.1, by rw [divisor_mul hx.1 hy.1,Finsupp.add_apply,hx.2,hy.2]⟩

lemma At.inv (hx : v.At m x) : v.At (-m) x⁻¹ :=
  ⟨inv_ne_zero hx.1, by rw [divisor_inv,Finsupp.neg_apply,hx.2]⟩

lemma At.div (hx : v.At m x) (hy : v.At n y) : v.At (m-n) (x/y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

lemma Halo.div (hx : v.Halo m x) (hy : v.At n y) : v.Halo (m-n) (x/y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.halo

lemma one_at (v : V K) : v.At 0 1 := ⟨one_ne_zero, by simp⟩

lemma Halo.at_iff (hx : v.Halo m x) : v.At m x ↔ ¬ v.Halo (m+1) x := by
  simp only [Halo, At, not_forall, not_le, Int.lt_add_one_iff, exists_prop]
  exact ⟨fun h ↦ ⟨h.1,h.2.le⟩, fun h ↦ ⟨h.1,h.2.antisymm (hx h.1)⟩⟩

lemma At.close (hx : v.At m x) (hy : v.Halo n (y-x)) (h : m < n) : v.At m y := by
  have : v.Halo m y := by simpa using (hy.mono h.le).add hx.halo
  rw [this.at_iff]
  refine fun h' ↦ hx.halo.at_iff.mp hx ?_
  simpa using h'.sub (hy.mono h)

lemma exists_at (v : V K) (m : ℤ) : ∃ x, v.At m x := by
  let i (n : ℤ) : D K := Finsupp.single v n
  have : ¬ (i m).lat ≤ (i (m+1)).lat := by
    rw [D.lat_le]
    intro h
    simpa [i] using h v
  obtain ⟨x,hx,ne⟩ := Set.not_subset.mp this
  have h := lat.mp hx
  have : v.Halo m x := by simpa [i] using h v
  refine ⟨x,this.at_iff.mpr fun h' ↦ ne (lat.mpr fun w ↦ ?_)⟩
  by_cases he : v = w
  · subst w; simpa [i]
  · simpa [i,he] using h w

end V

namespace D

lemma mul_lat {I J : D K} (hx : x ∈ I.lat) (hy : y ∈ J.lat) :
    x*y ∈ lat (I+J) :=
  V.lat.mpr fun v ↦ (V.lat.mp hx v).mul (V.lat.mp hy v)

lemma exists_ne (I : D K) : ∃ x ∈ I.lat, x ≠ 0 := by
  by_contra! h
  exact I.fi.ne_zero (bot_unique fun _ hx ↦ by rw [h _ hx]; exact FractionalIdeal.zero_mem _)

open scoped nonZeroDivisors in
lemma split {I J : D K} (hx : x ∈ lat (I ⊓ J)) : ∃ y ∈ I.lat, ∃ z ∈ J.lat, y+z = x := by
  have hne : I.fi.val ⊔ J.fi.val ≠ 0 := fun h ↦ I.fi.ne_zero
    (bot_unique (le_sup_left.trans (le_of_eq h)))
  let U : FI K := Units.mk0 _ hne
  have le : U.fac ≤ I ⊓ J := le_inf
    (by rw [← fi_le,fi_fac]; exact (le_sup_left (α := FractionalIdeal (𝓞 K)⁰ K)))
    (by rw [← fi_le,fi_fac]; exact (le_sup_right (α := FractionalIdeal (𝓞 K)⁰ K)))
  have h := lat_le.mpr le hx
  rw [lat,fi_fac] at h
  exact (Submodule.mem_sup (p := (I.fi.val : Submodule (𝓞 K) K))
    (p' := (J.fi.val : Submodule (𝓞 K) K))).mp h

end D

private lemma singleApprox (I : D K) (v : V K) (x : K) :
    ∃ z, v.Halo (I v) (z-x) ∧ ∀ w : V K, w ≠ v → w.Halo (I w) z := by
  let A := I.update v (divisor x v)
  let B := (divisor x).update v (I v)
  have : x ∈ D.lat (A ⊓ B) := V.lat.mpr fun w ↦ (w.self_halo x).mono (by
    by_cases h : w = v <;> simp [A,B,h])
  obtain ⟨z,hz,y,hy,e⟩ := D.split this
  refine ⟨z, ?_, fun w h ↦ by simpa [A,h] using V.lat.mp hz w⟩
  rw [show z-x = -y by rw [← e]; abel]
  simpa [B] using (V.lat.mp hy v).neg

lemma approxD (I : D K) (t : Finset (V K)) (a : V K → K) :
    ∃ x : Kˣ, (∀ v ∈ t, v.Halo (I v) ((x : K)-a v)) ∧
      ∀ v : V K, v ∉ t → v.Halo (I v) x := by
  have aux : ∃ x : K, (∀ v ∈ t, v.Halo (I v) (x-a v)) ∧
      ∀ v : V K, v ∉ t → v.Halo (I v) x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert v t hv ih =>
      obtain ⟨x,hx,hx'⟩ := ih
      obtain ⟨y,hy,hy'⟩ := singleApprox I v (a v)
      refine ⟨x+y,fun w hw ↦ ?_,fun w hw ↦ ?_⟩
      · rcases Finset.mem_insert.mp hw with rfl|h
        · rw [add_sub_assoc]
          exact (hx' w hv).add hy
        · rw [add_comm,add_sub_assoc]
          exact (hy' w (by rintro rfl; contradiction)).add (hx w h)
      · simp only [Finset.mem_insert,not_or] at hw
        exact (hx' w hw.2).add (hy' w hw.1)
  obtain ⟨x,hx,hx'⟩ := aux
  by_cases h : x = 0
  · subst x
    obtain ⟨y,hy,ne⟩ := I.exists_ne
    refine ⟨Units.mk0 y ne, fun v hv ↦ ?_, fun v _ ↦ V.lat.mp hy v⟩
    simpa [sub_eq_add_neg] using (V.lat.mp hy v).add (hx v hv)
  exact ⟨Units.mk0 x h,hx,hx'⟩

section
omit [NumberField K]

def D.fill (I : D K) (t : Finset (V K)) (m : V K → ℤ) : D K :=
  Finsupp.ofSupportFinite (fun v ↦ if v ∈ t then m v else I v)
    ((t ∪ I.support).finite_toSet.subset (by intro v; simp; split <;> simp_all))

lemma D.fill_apply (I : D K) (t : Finset (V K)) (m : V K → ℤ) (v : V K) :
    I.fill t m v = if v ∈ t then m v else I v := rfl
end

/-- Approximation with integrality constraint outside. -/
lemma approximate (I : D K) (t : Finset (V K)) (a : V K → K) (m : V K → ℤ) :
    ∃ x : Kˣ, (∀ v ∈ t, v.Halo (m v) ((x : K)-a v)) ∧
      ∀ v ∉ t, I v ≤ divisor (x : K) v := by
  obtain ⟨x,h,h'⟩ := approxD (I.fill t m) t a
  exact ⟨x,fun v hv ↦ by simpa [D.fill_apply,hv] using h v hv,
    fun v hv ↦ by simpa [D.fill_apply,hv] using h' v hv x.ne_zero⟩

lemma hit (I : D K) (t : Finset (V K)) :
    ∃ x : Kˣ, I ≤ divisor (x : K) ∧ ∀ v ∈ t, divisor (x : K) v = I v := by
  choose a ha using (fun v : V K ↦ v.exists_at (I v))
  obtain ⟨x,h,h'⟩ := approximate I t a (fun v ↦ I v + 1)
  have e := fun v hv ↦ ((ha v).close (h v hv) (by simp)).2
  refine ⟨x,fun v ↦ ?_,e⟩
  by_cases hv : v ∈ t
  · exact (e v hv).ge
  exact h' v hv
