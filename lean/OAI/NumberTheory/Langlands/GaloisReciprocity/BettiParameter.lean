module

public import OAI.AlgebraicGeometry.Langlands.Betti.Colors
public import OAI.NumberTheory.Langlands.ParamArchDefs
import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.LocalWeil.Presentation
import OAI.NumberTheory.Langlands.FRep.FRepRestriction

/-!
# Literal archimedean parameter from a Betti space

As in P8 `eq:hasse-arch`. Positive color `a` is Hodge bidegree `(a,k−a)`.
The real generator uses the ℂ-*linear* conjugation action on cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open AlgebraicGeometry.Langlands.Betti LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {k : ℕ}

/-- The parameter acts with the specified z and j actions on the given sectors. -/
def BettiParameter (C : Colors k V)
    (bar : absDegree K = 1 → Module.End ℂ V) (P : Param (LocalWeil K)) : Prop :=
  ∃ e : V ≃ₗ[ℂ] P.rep,
    (∀ a x, x ∈ C.sector a → ∀ z : ℂˣ,
      P.rep.ρ (ofComplex K z) (e x) =
        ((z:ℂ)^(-a) * (star (z:ℂ))^(a-k)) • e x) ∧
    ∀ h a x, x ∈ C.sector a →
      P.rep.ρ (j K) (e x) = (-1:ℂ)^a • e (bar h x)

namespace BP

variable (K) (C : Colors k V) (bar : absDegree K = 1 → Module.End ℂ V)

def pow (k : ℕ) (z : ℂˣ) (a : ℤ) : ℂ :=
  z.val^(-a) * (star z.val)^(a-k)


def onZ : ℂˣ →* Module.End ℂ V where
  toFun z := C.scale (pow k z)
  map_one' := LinearMap.ext fun x => by
    rw [show pow k 1 = fun _ => 1 by ext; simp [pow], C.scale_one]
    rfl
  map_mul' z w := LinearMap.ext fun x => by
    rw [show pow k (z*w) = fun a => pow k z a * pow k w a by
      ext; simp [pow, mul_zpow]; ring]
    exact (C.scale_scale _ _ _).symm

lemma onZ_sector (z) {a x} (hx : x ∈ C.sector a) : onZ C z x = pow k z a • x :=
  C.scale_sector _ hx

def onJ : Module.End ℂ V :=
  if h : absDegree K = 1 then bar h ∘ₗ C.scale (fun a => (-1:ℂ)^a) else 1

variable {K}

omit [LocalFld K] [IsArch K] in
lemma onJ_sector (h) {a x} (hx : x ∈ C.sector a) :
    onJ K C bar x = (-1:ℂ)^a • bar h x := by
  rw [onJ,dite_eq_left h,LinearMap.comp_apply,C.scale_sector _ hx,map_smul]


structure Good : Prop where
  swap h a x : x ∈ C.sector a → bar h x ∈ C.sector (k-a)
  sq h x : bar h (bar h x) = x

theorem Good.lift (g : Good C bar) :
    ∃ ρ : LocalWeil K →* Module.End ℂ V,
      (∀ z, ρ (ofComplex K z) = onZ C z) ∧ ρ (j K) = onJ K C bar := by
  apply exists_archLift
  · intro h
    ext x
    induction x using C.induction with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
    | pure a x hx =>
      rw [pow_two, Module.End.mul_apply, onJ_sector C bar h hx, map_smul,
        onJ_sector C bar h (g.swap _ _ _ hx), g.sq, smul_smul,
        onZ_sector _ _ hx]
      congr 1
      simp [pow, ← zpow_add₀]
      rw [← zpow_neg, ← zpow_add₀ (by norm_num)]
      rw [show -a+(a-k) = -(k:ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]; simp
  · intro h z
    ext x
    induction x using C.induction with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
    | pure a x hx =>
      rw [Module.End.mul_apply,Module.End.mul_apply,
        onZ_sector _ _ hx, map_smul, onJ_sector _ _ h hx, map_smul,
        onZ_sector _ _ (g.swap _ _ _ hx),
        show pow k (star z) (k-a) = pow k z a by simp [pow]; ring, smul_comm]
  · intro h
    rw [onJ,dite_eq_right (by omega)]


private lemma ss (X : FRep ℂ ℂˣ) (b : V ≃ₗ[ℂ] X)
    (h : ∀ z x, X.ρ z (b x) = b (onZ C z x)) :
    X.Semisimple := by
  let I := (a : ℤ) × {x : V // x ∈ C.sector a ∧ x ≠ 0}
  let S (i : I) : X.Subrep := ⟨ℂ ∙ (b i.2.val), by
    intro z y hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, h, onZ_sector _ _ i.2.property.1, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩
  refine FRep.semisimple_of_iSup (S := S) (fun i => (FRep.simple_of_dim_one ?_).semisimple) ?_
  · exact finrank_span_singleton ((map_ne_zero_iff b b.injective).mpr i.2.property.2)
  rw [← top_le_iff]
  rintro y -
  change y ∈ (⨆ i,S i).toSubmodule
  obtain ⟨x,rfl⟩ := b.surjective y
  induction x using C.induction with
  | add _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | pure a x hx =>
    by_cases h : x = 0
    · rw [h,map_zero]; exact zero_mem _
    exact le_iSup S ⟨a,_,hx,h⟩ (Submodule.mem_span_singleton_self _)


theorem iff_trace [FiniteDimensional ℂ V] (g : Good C bar) (P : Param (LocalWeil K)) :
    BettiParameter C bar P ↔
    (∀ z, P.char (ofComplex K z) = LinearMap.trace ℂ V (onZ C z)) ∧
    (absDegree K = 1 → ∀ z, P.char (ofComplex K z * j K) =
      LinearMap.trace ℂ V (onZ C z * onJ K C bar)) := by
  constructor
  · rintro ⟨e,H,J⟩
    let f := e.conjAlgEquiv ℂ
    have hz z : P.rep.ρ (ofComplex K z) = f (onZ C z) := by
      ext y; obtain ⟨x,rfl⟩ := e.surjective y
      induction x using C.induction with
      | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
      | pure a x hx =>
        rw [H _ _ hx]
        change _ = e (onZ C z (e.symm (e x)))
        rw [e.symm_apply_apply, onZ_sector _ _ hx, map_smul]; rfl
    have hj (h : absDegree K = 1) : P.rep.ρ (j K) = f (onJ K C bar) := by
      ext y; obtain ⟨x,rfl⟩ := e.surjective y
      induction x using C.induction with
      | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
      | pure a x hx =>
        rw [J h _ _ hx]
        change _ = e (onJ K C bar (e.symm (e x)))
        rw [e.symm_apply_apply, onJ_sector _ _ h hx, map_smul]
    rw [← P.char_rep]
    refine ⟨fun z => ?_, fun h z => ?_⟩
    · rw [FRep.char,hz]; exact LinearMap.trace_conj' _ e
    · rw [FRep.char,map_mul,hz,hj h,← map_mul]; exact LinearMap.trace_conj' _ e

  · rintro ⟨H,J⟩
    obtain ⟨ρ,hz,hj⟩ := Good.lift C bar g
    let b := (Module.finBasis ℂ V).equivFun
    let X : FRep ℂ (LocalWeil K) := ⟨_, (b.conjAlgEquiv ℂ).toAlgHom.toMonoidHom.comp ρ⟩
    have hb w x : X.ρ w (b x) = b (ρ w x) :=
      congrArg (b ∘ ρ w) (b.symm_apply_apply x)
    have hs : X.Semisimple := by
      rw [← FRep.semisimple_comp_iff_of_finiteIndex _ (ofComplex K).toMonoidHom]
      exact ss C _ b (fun z x => by rw [← hz]; exact hb _ _)
    have hc : P.char = X.char := by
      funext w
      refine Eq.trans ?_ (LinearMap.trace_conj' (ρ w) b).symm
      cases w using arch_cases with
      | pos z => rw [hz,H]
      | neg h z => rw [map_mul,hz,hj,J h]
    obtain ⟨f⟩ := (P.rep_iso hs hc).symm
    let e := b.trans f.toLinearEquiv
    have he w x : P.rep.ρ w (e x) = e (ρ w x) :=
      (f.toIntertwiningMap.isIntertwining _ _ w (b x)).symm.trans
        (congrArg f.toIntertwiningMap (hb w x))
    refine ⟨e, fun _ _ hx z => ?_, fun h _ _ hx => ?_⟩
    · rw [he,hz,onZ_sector _ _ hx,map_smul]; rfl
    · rw [he,hj,onJ_sector _ _ h hx,map_smul]

end BP
end OAI.NumberTheory.Langlands.GaloisReciprocity
