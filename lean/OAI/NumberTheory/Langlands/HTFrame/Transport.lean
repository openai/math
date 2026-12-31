module

public import OAI.NumberTheory.Langlands.FRep.LocalHT
import OAI.NumberTheory.Langlands.FRep.Admissible

/-!
# Transporting labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.HTFrame


open FRep

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

section

variable {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]
  {X Y : FRep E G}
  (i : G →* Gp p) (τ : fixedBase i →ₐ[ℚ_[p]] E) (n : ℤ)

lemma preserves (f : X.Hom Y) (x) (h : x ∈ X.DdRFiber i τ ⊓ X.DdRFil i n) :
    PT.map f.toLinearMap LinearMap.id x ∈ Y.DdRFiber i τ ⊓ Y.DdRFil i n := by
  have hp := map_left_mem_periods f h.1.1
  refine ⟨⟨hp, fun a => ?_⟩, hp, ?_⟩
  · have r := PT.map_rmul f.toLinearMap (AlgHom.id ℚ_[p] (BdR p))
      (algebraMap (QpBar p) _ a) x
    rw [h.1.2 a, map_smul] at r
    exact r.symm
  · obtain ⟨y,rfl⟩ := h.2.2
    exact ⟨PT.map f.toLinearMap LinearMap.id y, by simp [PT.map_map]⟩

omit [PeriodRings] in
lemma dim_transfer {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module E A] [Module E B]
    (u : A ≃ₗ[E] B) (S : Submodule E A) (T : Submodule E B)
    (fwd : ∀ x ∈ S, u x ∈ T) (bwd : ∀ y ∈ T, u.symm y ∈ S) :
    Module.finrank E S = Module.finrank E T := by
  let v : S ≃ₗ[E] T := {
    u.toLinearMap.restrict fwd with
    invFun := u.symm.toLinearMap.restrict bwd
    left_inv x := Subtype.ext (u.symm_apply_apply x)
    right_inv x := Subtype.ext (u.apply_symm_apply x) }
  exact v.finrank_eq

lemma dim_iso (h : X.Iso Y) : X.dimDdRFil i τ n = Y.dimDdRFil i τ n := by
  obtain ⟨e⟩ := h
  let u := PT.congr e.toLinearEquiv (LinearEquiv.refl ℚ_[p] (BdR p))
  let S (X : FRep E G) := X.DdRFiber i τ ⊓ X.DdRFil i n
  have fwd (x) (hx : x ∈ S X) : u x ∈ S Y := preserves i τ n e.toIntertwiningMap x hx
  have bwd (x) (hx : x ∈ S Y) : u.symm x ∈ S X := preserves i τ n e.symm.toIntertwiningMap x hx
  exact dim_transfer u _ _ fwd bwd

lemma htLabels_iso (h : X.Iso Y) : X.htLabels i τ = Y.htLabels i τ := by
  simp_rw [htLabels, fun n => dim_iso i τ n h]

end

lemma localHT_iso {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X Y : FRep (QpBar p) (AbsGal K)} (h : X.Iso Y) : X.localHT = Y.localHT :=
  funext (fun _ => htLabels_iso _ _ h)

end OAI.NumberTheory.Langlands.HTFrame
