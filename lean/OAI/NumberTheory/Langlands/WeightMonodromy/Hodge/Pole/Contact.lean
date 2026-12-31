module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.SailBound
public import OAI.ArithmeticGeometry.Langlands.Adic.AxTransport

/-!
# Contact accuracy

A subring of regular functions: specializations at edges match pure Galois
twists with errors decaying faster than any exponential, on the unit
circle. Using Ax transport, this applies to twists of elements with a
linear orbit modulus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Sen.CC Filter

variable [Theory] {p : ℕ} [Fact p.Prime] {b : Band p}

def pureTwist (g : Gp p) : Twist p :=
  ⟨Tilt.galois g, Tilt.norm_smul_galois _⟩

structure Contact (f : Twist p → b.R) : Prop where
  mem : f ∈ regular b
  close (n : ℕ) : ∀ᶠ v : ℕ in atTop, ∀ ψ g, Edge v ψ g →
    Deep p (b.center (f ψ - f (pureTwist g))) (n * (v : ℝ))

lemma contact_const (x : b.R) : Contact (fun _ => x) :=
  ⟨regular_const _ _, fun _ => Eventually.of_forall fun _ _ _ _ => by simp⟩

variable {f u : Twist p → b.R}

lemma Contact.bounded (hf : Contact f) :
    ∀ᶠ v : ℕ in atTop, ∀ ψ, Deep p (b.center (f ψ)) (-(v : ℝ)) := by
  obtain ⟨c,hc⟩ := regular_bound hf.mem
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-c))] with v hv ψ
  exact ((hc ψ).mono (neg_le.mp hv)).of_norm_le (B.norm_res_le ..)

lemma Contact.sub (hf : Contact f) (hu : Contact u) :
    Contact (fun ψ => f ψ - u ψ) := by
  refine ⟨(regular b).sub_mem hf.mem hu.mem, fun n => ?_⟩
  filter_upwards [hf.close n, hu.close n] with v h k ψ g he
  rw [sub_sub_sub_comm, map_sub]
  exact (h ψ g he).sub (k ψ g he)

lemma Contact.mul (hf : Contact f) (hu : Contact u) :
    Contact (fun ψ => f ψ * u ψ) := by
  refine ⟨(regular b).mul_mem hf.mem hu.mem, fun n => ?_⟩
  filter_upwards [hf.close (n+1), hu.close (n+1), hf.bounded, hu.bounded]
    with v h k hbf hbu ψ g he
  rw [← sub_add_sub_cancel (f ψ * u ψ) (f (pureTwist g) * u ψ),
    ← sub_mul, ← mul_sub, map_add, map_mul, map_mul]
  exact ((h ψ g he).mul (hbu ψ) |>.mono (by push_cast; linarith)).add
    (((hbf _).mul (k ψ g he)).mono (by push_cast; linarith))

variable (b) in
def contactRing : Subring (Twist p → b.R) where
  carrier := {f | Contact f}
  zero_mem' := contact_const 0
  one_mem' := contact_const 1
  neg_mem' {f} hf := by rw [← zero_sub]; exact Contact.sub (contact_const 0) hf
  add_mem' {f u} hf hu := by
    rw [← sub_neg_eq_add, ← zero_sub u]
    exact Contact.sub hf (Contact.sub (contact_const 0) hu)
  mul_mem' := Contact.mul

def OrbitModulus (x : b.R) : Prop :=
  ∀ n : ℕ, ∀ᶠ v : ℕ in atTop,
    ∃ M : IntermediateField ℚ_[p] (QpBar p),
      FiniteDimensional ℚ_[p] M ∧ Module.finrank ℚ_[p] M ≤ p^(v^2) ∧
      ∀ g ∈ M.fixingSubgroup, Deep p (g • x - x) (n*(v : ℝ))

lemma contact_map [Adic.AxTransport] {x : b.R} (hx : OrbitModulus x) :
    Contact (fun ψ => ψ.map b.I x) := by
  have h1 : (1 : ℝ) ∈ b.I := ⟨b.lt.le,b.gt.le⟩
  obtain ⟨δ,hδ,hl,hr⟩ : ∃ δ : ℝ, 0 < δ ∧ 1-δ ∈ b.I ∧ 1+δ ∈ b.I := by
    let δ := min (1-b.s) (b.s*p-1)
    have hd : 0 < δ := lt_min (sub_pos.mpr b.lt) (sub_pos.mpr b.gt)
    exact ⟨δ, hd, ⟨le_sub_comm.mp (min_le_left ..), (sub_lt_self _ hd).le.trans h1.2⟩,
      ⟨h1.1.trans (le_add_of_nonneg_right hd.le), le_sub_iff_add_le'.mp (min_le_right ..)⟩⟩
  obtain ⟨K,hK⟩ := Adic.AxTransport.compare p δ hδ
  obtain ⟨d,hd⟩ := exists_deep p x
  refine ⟨regular_map _ _, fun n => ?_⟩
  let r := 1 + K * ((n : ℝ)+1)^2
  filter_upwards [hx (K*(n+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-d)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 1 r))]
    with v h hv hw ψ g he
  obtain ⟨M,hfin,hdegree,ho⟩ := h
  let c := (p : ℚ_[p])^v
  have hc : ‖c‖ = pRad p v := by
    rw [pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
    simp [c]
  have hle : (v : ℝ)^2 + K * ((((n+1)*v : ℕ) : ℝ))^2 ≤ (v : ℝ)^4 := by
    have hw' := max_le_iff.mp hw
    calc
      _ = r * v^2 := by unfold r; push_cast; ring
      _ ≤ (v : ℝ)^2 * v^2 :=
        mul_le_mul_of_nonneg_right (hw'.2.trans (le_self_pow₀ hw'.1 (by decide))) (sq_nonneg _)
      _ = _ := by ring
  have hx' : ‖c • x‖ ≤ 1 := by
    rw [norm_smul, hc, ← pRad_zero p]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (pRad_pos ..).le
      _ ≤ _ := by rw [← pRad_add, pRad_le_pRad]; exact neg_le_iff_add_nonneg.mp hv
  have test (i) (hi : i ∈ M.fixingSubgroup) :
      B.gauss 1 (i • (c • x) - c • x) ≤ pRad p (K * ((((n+1)*v : ℕ) : ℝ))) := by
    rw [smul_comm, ← smul_sub, B.gauss_smul, hc]
    refine (mul_le_of_le_one_left (B.gauss_nonneg ..)
      (by rw [← pRad_zero p, pRad_le_pRad]; positivity)).trans ?_
    simpa only [Nat.cast_mul, mul_assoc] using (B.gauss_le_norm _ h1).trans (ho i hi)
  have hout := hK ((n+1)*v) (v^2) (by simpa using hle)
    ψ.f ψ.isom g he.2 M hdegree b.I hl hr (c • x)
    ((B.gauss_le_norm _ hl).trans hx') ((B.gauss_le_norm _ hr).trans hx') test
  have e : (((n+1)*v : ℕ) : ℝ) = (v : ℝ) + n*v := by push_cast; ring
  rw [map_smul, smul_comm g, ← smul_sub, B.gauss_smul, hc, e, pRad_add,
    mul_le_mul_iff_right₀ (pRad_pos ..)] at hout
  rw [Deep, B.norm_unit, Band.center, B.gauss_res]
  · exact hout
  · simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
