module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild.WeilKernel
public import OAI.NumberTheory.Langlands.FRep.Delta
import OAI.NumberTheory.Langlands.FRep.Descent
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.FRep.Cyclic
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-!
# Descent via inertia splitting and rational kernel characters
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild

open FRep WeilDegree

variable {k l W : Type} [Field k] [CharZero k] [Field l] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open Function Module

variable {X : FRep k W}

omit [CharZero k] in
private lemma mult [IsAlgClosed k] (X : FRep k W) (S : FRep k (inertia W))
    (hx : X.Simple) (hs : S.Simple) :
    S.homDim (X.comp (inertia W).subtype) ≤ 1 := by
  classical
  let : IsCyclic (W ⧸ inertia W) :=
    isCyclic_of_injective _ (QuotientGroup.kerLift_injective (degHom W))
  let i : Irr k (inertia W) := ⟨S.cl, (Class.simple_cl S).2 hs⟩
  have hss := (Class.semisimple_cl _).2 (hx.semisimple_normal (inertia W))
  rw [← Class.homDim_cl, show S.cl = i.val from rfl, ← hss.count_eq_homDim, Class.factors_cl]
  by_cases h : i ∈ (X.comp (inertia W).subtype).factors
  · exact (hx.count_res_of_cyclic h).le
  · rw [Multiset.count_eq_zero.2 h]; decide

omit [CharZero k] [CharZero l] in
private lemma powers {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module l M] [Module k N] (i : M → N)
    {u : (End l M)ˣ} {v : (End k N)ˣ} (hi : Semiconj i u.val v.val)
    (z : ℤ) : Semiconj i (u ^ z).val (v ^ z).val := by
  induction z using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero]; exact fun _ => rfl
  | succ n ih =>
    rw [zpow_add, zpow_add, zpow_one, zpow_one, Units.val_mul, Units.val_mul]
    intro x; rw [End.mul_apply, End.mul_apply, ih, hi]
  | pred n ih =>
    intro x
    apply ((End.isUnit_iff _).mp v.isUnit).injective
    rw [← hi, ← End.mul_apply, ← End.mul_apply, ← Units.val_mul, ← Units.val_mul,
      ← zpow_one_add, ← zpow_one_add, add_sub_cancel, ih]

variable (σ : l →+* k)

omit [CharZero l] in
private lemma rebuild (h : X.OpenKer) {Y : FRep l W} {e : Y.Hom Y}
    (he : Nilpotent.Related (e.map σ) (d h)) :
    ∃ Z : FRep l W, (Z.map σ).Iso X := by
  obtain ⟨f, hf⟩ := he
  let i : Y →ₛₗ[σ] X := f.toLinearEquiv.toLinearMap.comp (Y.toMap σ)
  have hi : Injective i := f.toLinearEquiv.injective.comp (Y.injective_toMap σ)
  have hiρ (g : W) (y : Y) : i (Y.ρ g y) = (X.fss h).ρ g (i y) := by
    change f (Y.toMap σ _) = _
    rw [← ρ_toMap]
    exact f.isIntertwining _ _ g _
  let u : End l Y := e.toLinearMap + 1
  have hu : Semiconj i u (U X).val := by
    intro y
    change i (e y + y) = _
    rw [map_add, ← plus h]
    congr 1
    change f (Y.toMap σ (e y)) = _
    rw [← Hom.map_toMap, hf]
    rfl
  have hui : Injective u := by
    intro x y hxy
    apply hi
    apply ((End.isUnit_iff _).mp (U X).isUnit).injective
    rw [← hu, ← hu, hxy]
  let v := ((End.isUnit_iff u).mpr ⟨hui, LinearMap.injective_iff_surjective.mp hui⟩).unit
  let r (g : W) : End l Y := Y.ρ g * (v ^ deg g).val
  have hr (g : W) (y : Y) : i (r g y) = X.ρ g (i y) := by
    unfold r
    rw [End.mul_apply, hiρ, powers i (u := v) hu (deg g) y, ← rep]
  let ρ : Representation l W Y :=
    { toFun := r
      map_one' := LinearMap.ext fun y => hi (by rw [hr, map_one, End.one_apply, End.one_apply])
      map_mul' := fun a b => LinearMap.ext fun y => hi (by
        rw [hr, End.mul_apply, hr, hr, map_mul, End.mul_apply]) }
  exact ⟨of ρ, iso_map_of_isBC i hr
    ((IsBC.equiv f.toLinearEquiv).comp (Y.isBC_toMap σ))⟩

omit [CharZero l] in
lemma descend [IsAlgClosed k] {Q : Type} [Group Q] [Finite Q]
    (h : X.OpenKer) (π : inertia W →* Q) (hπ : Surjective π)
    (hx : π.ker ≤ (X.comp (inertia W).subtype).ρ.ker) (hd : DeltaExpansion σ Q)
    (hc : ∀ b g, (K h b).char g ∈ Set.range σ) :
    ∃ Z : FRep l W, (Z.map σ).Iso X := by
  suffices ∀ i, ∃ P : FRep l W, (P.map σ).Iso (Nilpotent.piece (d h) i) by
    obtain ⟨Y, e, he⟩ := Nilpotent.descend _ σ (semisimple_fss h) (nilpotent_d h) this
    exact rebuild σ h he
  intro i
  have hsub := Nilpotent.piece_isSubquotient (d h) i
  refine descend_of_delta (inertia W).subtype mult σ
    (hsub.semisimple (semisimple_fss h)) ?_ hπ ?_ hd
  · intro g
    rw [Nilpotent.piece_char]
    exact σ.range.sub_mem (σ.range.sub_mem (hc _ _) (hc _ _))
      (σ.range.sub_mem (hc _ _) (hc _ _))
  intro g hg
  suffices g.val ∈ (X.fss h).ρ.ker from ((TensorGenerated.refl _).isSubquotient hsub).ker_le this
  have hv : X.ρ g.val = 1 := hx hg
  rw [MonoidHom.mem_ker, ρ_fss, hv, Jordan.ss_one]

end OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild
