module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.CertificateLemmas
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import OAI.NumberTheory.Transcendence.Groups.VecSpan

/-!
# Index control

Actual saturation index bound for Comb.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix

variable {Ω I : Type} {l : Filter Ω} {k : Ω → ℝ}

def decode (X : Set (I → ℚ_[2])) : overSpan X →+ (I → ℤ_[2]) where
  toFun x i := ⟨x.val i, x.property.2 i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ScaledLatticeProjection.index [Fintype I] {X : Set (I → ℚ_[2])} {C d} (h : ScaledLatticeProjection C d X) :
    saturationIndex X ∣ d ^ Fintype.card I := by
  let N := (nsmulAddMonoidHom (α := I → ℤ_[2]) d).range
  have lower : N.comap (decode X) ≤ (innerSpan X).addSubgroupOf (overSpan X) := by
    rintro x ⟨y,e⟩
    let v : I → ℚ_[2] := fun i => y i
    have eq : (d : ℚ_[2]) • v = x.val := by
      ext i
      have ei : d • y i = (decode X x) i := congrFun e i
      rw [← Nat.cast_smul_eq_nsmul ℤ_[2]] at ei
      change (d : ℚ_[2]) * (y i) = ↑((decode X x) i)
      rw [← ei, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast]
    have hv : v ∈ Submodule.span ℚ_[2] X :=
      (Submodule.smul_mem_iff _ (show (d : ℚ_[2]) ≠ 0 from Nat.cast_ne_zero.mpr h.pos.ne')).mp
        (eq.symm ▸ x.property.1)
    change x.val ∈ Submodule.span ℤ_[2] X
    rw [← eq, ← h.fixed v hv]
    exact h.traces.mulVec (fun i => (y i).property)
  calc
    _ ∣ (N.comap (decode X)).index := AddSubgroup.index_dvd_of_le lower
    _ ∣ N.index := by rw [AddSubgroup.index_comap]; apply AddSubgroup.relIndex_dvd_index_of_normal
    _ ∣ _ := by
      unfold N
      rw [Arith.nsmul_index_pi_const, Arith.nsmul_index_padicInt 2 h.pos.ne']
      exact pow_dvd_pow_of_dvd pow_padicValNat_dvd _

lemma intoOver {X : Set (I → ℚ_[2])} (h : ∀ x ∈ X, IntegralAtTwo x) :
    innerSpan X ≤ overSpan X := by
  intro v hv
  refine ⟨fieldSpan hv, ?_⟩
  change v ∈ stdLattice
  change v ∈ Submodule.span ℤ_[2] X at hv
  induction hv using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero => exact zero_mem _
  | add _ _ _ _ i j => exact add_mem i j
  | smul a x _ i =>
    intro j
    change ‖(a : ℚ_[2]) * x j‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.property).trans (i j)

lemma Quiet.pow {Ω' : Type*} {l : Filter Ω'} {k} [Grows l k] {R : Type*} [SeminormedRing R]
    {x : Ω' → R} (h : Quiet l k x) (m : ℕ) : Quiet l k (fun n => x n ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Quiet.const _
  | succ _ ih => simp only [pow_succ]; exact ih.mul h

lemma Comb.bounty [Fintype I] {X : Ω → Set (I → ℚ_[2])} (h : Comb l k X) (hk : Tendsto k l atTop)
    (hX : ∀ᶠ n in l, ∀ v ∈ X n, IntegralAtTwo v) : Bounty l k X := by
  have : Grows l k := ⟨hk⟩
  obtain ⟨M,hM,t⟩ := h.square
  obtain ⟨d,_,hd,-,u⟩ := compression hM t
  refine ⟨h, ⟨_, hM.range, ?_⟩, hX.mono (fun _ => intoOver), ?_, ?_⟩
  · filter_upwards [t] with n a
    change Groups.vecSpan (algebraMap ℚ ℚ_[2]) _ = _
    rw [Groups.vecSpan_range, range_mulVecLin]
    exact a.eq
  · exact u.mono fun _ a => Nat.pos_of_dvd_of_pos a.index (pow_pos a.pos _)
  · apply (hd.pow (Fintype.card I)).mono
    filter_upwards [u] with n a
    rw [← Nat.cast_pow, Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast Nat.le_of_dvd (pow_pos a.pos _) a.index

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
