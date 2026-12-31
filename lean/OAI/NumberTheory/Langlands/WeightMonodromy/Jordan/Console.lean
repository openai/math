module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voice
public import OAI.LinearAlgebra.Langlands.Saturate

/-!
# Splitting off passive coordinates

Isometric shear putting W into the passive coordinates v; active
coordinates are then the quotient by W. Operators preserving W
restrict and descend.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Module

variable {K ι κ : Type} [NormedField K] [Fintype κ]

structure Console (W : Submodule K (κ → K)) (ι : Type) [Fintype ι] where
  v : Finset ι
  pan : (κ → K) ≃ₗ[K] (ι → K)
  iso (x) : ‖pan x‖ = ‖x‖
  zero (x) : cut (active v) (pan x) = 0 ↔ x ∈ W

namespace Console

open LinearAlgebra.Langlands

variable [Fintype ι]

theorem exists_console [IsUltrametricDist K] (W : Submodule K (κ → K))
    (card : Fintype.card κ = Fintype.card ι) : Nonempty (Console W ι) := by
  classical
  obtain ⟨s,e,-,iso,ker,-⟩ := exists_isometric_coordinates W
  let g := Fintype.equivOfCardEq card
  let r : (κ → K) ≃ₗ[K] (ι → K) :=
    { toFun := fun x ↦ x ∘ g.symm
      invFun := fun y ↦ y ∘ g
      left_inv := by intro x; ext; simp
      right_inv := by intro x; ext; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let v := (g.symm ⁻¹' s).toFinset
  refine ⟨⟨v,e.trans r,?_,?_⟩⟩
  · intro x
    rw [LinearEquiv.trans_apply, ← iso x]
    change ‖e x ∘ g.symm‖ = _
    exact g.symm.surjective.pi_norm_comp _
  · intro x
    rw [ker]
    constructor
    · intro h i hi
      have vi : g i ∈ active v := by simpa [mem_active,v] using hi
      have : e x (g.symm (g i)) = 0 := congrFun h ⟨_,vi⟩
      simpa
    · intro h
      funext i
      exact h _ (by simpa [v] using mem_active.mp i.property)

variable {W : Submodule K (κ → K)} (P : Console W ι)

def read (s : Finset ι) : (κ → K) →ₗ[K] (s → K) :=
  cut s ∘ₗ P.pan.toLinearMap

def write (s : Finset ι) : (s → K) →ₗ[K] (κ → K) :=
  P.pan.symm.toLinearMap ∘ₗ pad s

theorem back (s x) : P.read s (P.write s x) = x := by
  change cut s (P.pan (P.pan.symm _)) = _
  rw [P.pan.apply_symm_apply, cut_pad]

theorem bound (s x) : ‖P.read s x‖ ≤ ‖x‖ :=
  (norm_cut ..).trans (P.iso _).le

theorem norm_write [IsUltrametricDist K] (s x) : ‖P.write s x‖ = ‖x‖ := by
  rw [← P.iso]
  change ‖P.pan (P.pan.symm _)‖ = _
  rw [P.pan.apply_symm_apply, norm_pad]

abbrev proj := P.read (active P.v)

theorem proj_zero {x} : P.proj x = 0 ↔ x ∈ W := P.zero x

theorem mem (x) : P.write P.v x ∈ W := by
  apply (P.zero _).mp
  change cut _ (P.pan (P.pan.symm _)) = _
  rw [P.pan.apply_symm_apply, active_pad]

theorem off {x} (hx : x ∈ W) : P.write P.v (P.read P.v x) = x := by
  have e := split_pad P.v (P.pan x)
  rw [(P.zero x).mpr hx,map_zero,add_zero] at e
  exact (P.pan.symm_apply_eq.mpr e)

variable {T : End K (κ → K)}

def focus (s : Finset ι) (T : End K (κ → K)) : End K (s → K) :=
  P.read s ∘ₗ T ∘ₗ P.write s

theorem focus_off (T : End K (κ → K)) {x} (hx : x ∈ W) :
    P.focus P.v T (P.read P.v x) = P.read P.v (T x) := by
  simp [focus,P.off hx]

theorem focus_on (stable : ∀ x ∈ W, T x ∈ W) (x) :
    P.focus (active P.v) T (P.proj x) = P.proj (T x) := by
  change P.proj (T _) = _
  rw [← sub_eq_zero, ← map_sub, ← map_sub, P.proj_zero]
  apply stable
  rw [← P.proj_zero, map_sub, P.back, sub_self]

variable [IsUltrametricDist K]

theorem focus_le (norm : ∀ x, ‖T x‖ = ‖x‖) (s x) :
    ‖P.focus s T x‖ ≤ ‖x‖ :=
  (P.bound _ _).trans (by rw [LinearMap.comp_apply,norm,P.norm_write])

theorem passive_iso (stable : ∀ x ∈ W, T x ∈ W)
    (norm : ∀ x, ‖T x‖ = ‖x‖) (x) : ‖P.focus P.v T x‖ = ‖x‖ := by
  change ‖P.read P.v (T (P.write _ _))‖ = _
  rw [← P.norm_write, P.off (stable _ (P.mem x)), norm, P.norm_write]

def dual := dotAdjEquiv P.pan.symm

omit [IsUltrametricDist K] in
theorem dot (x y) : P.pan x ⬝ᵥ P.dual y = x ⬝ᵥ y := by
  rw [dual,dot_dotAdjEquiv,P.pan.symm_apply_apply]

theorem norm_dual (x) : ‖P.dual x‖ = ‖x‖ := by
  apply le_antisymm
  · refine norm_dotAdj_le _ (fun y ↦ ?_) _
    rw [← P.iso,LinearEquiv.coe_coe,P.pan.apply_symm_apply]
  · have bound (y) : ‖P.dual.symm y‖ ≤ ‖y‖ := norm_dotAdj_le _ (fun _ ↦ (P.iso _).le) _
    simpa using bound (P.dual x)

end Console
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
