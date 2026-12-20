module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Score
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD

/-! Finite detection of forms by positive coefficients. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

/-- Finite detection in a finite dimensional space. -/
theorem finite_tests {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : ι → (V →ₗ[ℂ] ℂ)) (sep : ∀ v, (∀ i, l i v = 0) → v = 0) :
    ∃ s : Finset ι, ∀ v, (∀ i ∈ s, l i v = 0) → v = 0 := by
  -- As in FD.sample_one
  classical
  let K (s : Finset ι) : Submodule ℂ V := ⨅ i ∈ s, LinearMap.ker (l i)
  have mem (s) (v) : v ∈ K s ↔ ∀ i ∈ s, l i v = 0 := by simp [K]
  let d (s) := Module.finrank ℂ (K s)
  obtain ⟨s, hs⟩ := Nat.sInf_mem (Set.range_nonempty d)
  refine ⟨s, fun v hv => sep v (fun i => ?_)⟩
  have e : K (insert i s) = K s := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro w hw
      rw [mem] at hw ⊢
      exact fun j hj => hw j (Finset.mem_insert_of_mem hj)
    · change d s ≤ d _
      rw [hs]
      exact Nat.sInf_le (Set.mem_range_self _)
  exact (mem _ v).mp (e.symm ▸ (mem s v).mpr hv) i (Finset.mem_insert_self ..)

open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

namespace Tone

def stage (Γ : Subgroup SL(2, ℤ)) : Submodule ℂ Tone where
  carrier := { f | f.At Γ }
  zero_mem' := at_zero
  add_mem' := At.add
  smul_mem' c _ h := At.smul h c

theorem finite (Γ : Subgroup SL(2, ℤ)) [(Γ : Subgroup (GL (Fin 2) ℝ)).IsArithmetic] :
    FiniteDimensional ℂ (stage Γ) := by
  let i : stage Γ →ₗ[ℂ] ModularForm Γ 2 :=
    { toFun := fun f => f.val.form f.property
      map_add' := fun _ _ => DFunLike.coe_injective rfl
      map_smul' := fun _ _ => DFunLike.coe_injective rfl }
  have := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.finiteDim_ModularForm Γ 2
  exact FiniteDimensional.of_injective i fun _ _ h =>
    Subtype.ext (val_inj (congrArg DFunLike.coe h))

theorem const {f : Tone} {c : ℂ} (h : ∀ z, f.val z = c) : f = 0 := by
  suffices c = 0 by exact val_inj (by rw [map_zero]; ext; simp [h, this])
  obtain ⟨N,hN,hi⟩ := f.level
  let γ : SL(2, ℤ) := ⟨!![1,0;N,1], by simp [Matrix.det_fin_two]⟩
  have hg : γ ∈ Γ(N) := Gamma_mem.mpr (by simp [γ])
  have he := (slash_action_eq'_iff _ _ γ UpperHalfPlane.I).mp (congrFun (hi γ hg) _)
  rw [h, h, coe_I] at he
  by_contra hc
  rw [eq_comm, mul_eq_right₀ hc] at he
  have him := congrArg Complex.im he
  simp [γ, zpow_ofNat, pow_two, Complex.mul_im, Complex.mul_re] at him
  exact NeZero.ne N him

theorem mute {f : Tone} {N : ℕ} (hi : f.At (Gamma1 N))
    (h : ∀ n, 0 < n → f.notes n = 0) : f = 0 := by
  refine const (c := f.notes 0) fun z => ?_
  rw [← (score hi z).tsum_eq, tsum_eq_single 0]
  · simp
  exact fun n hn => by rw [h n (Nat.pos_of_ne_zero hn), zero_mul]

theorem sturm (N : ℕ) [NeZero N] :
    ∃ B : ℕ, ∀ f : Tone, f.At (Gamma1 N) →
      (∀ n, 0 < n → n ≤ B → f.notes n = 0) → f = 0 := by
  have := finite (Gamma1 N)
  let l (n : ℕ) : stage (Gamma1 N) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (n+1)).comp (notes.comp (stage _).subtype)
  obtain ⟨s,h⟩ := finite_tests l (fun f hf => Subtype.ext
    (mute f.property (by
      rintro (_|n) hn
      · omega
      · exact hf n)))
  refine ⟨s.sup (·+1), fun f hi hf => ?_⟩
  exact congrArg Subtype.val (h ⟨f,hi⟩ fun n hn =>
    hf (n+1) (by omega) (Finset.le_sup (f := (·+1)) hn))

end Tone
end OAI.NumberTheory.RankCircuits.XL.Classic
