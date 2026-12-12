module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.MTTannaka
public import OAI.NumberTheory.Transcendence.Groups.RSys.Goursat

/-!
# Functoriality of MT for tensor subcategories

Restriction is an algebraic map.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace RSys.GeneratedBy

open Pred.TensorIso modelPoints

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {X : RSys K I n} {Y : RSys K I m}
variable {R : Type*} [CommRing R] [Algebra ℚ R]

lemma evalModel_rep (h : Y.GeneratedBy X)
    (τ : X.Principal.BettiAut R)
    (x : modelPoints ℚ X.group R) (hx : x.val = τ.evalGenerator) :
    h.regular_rep.evalModel h.rationalOn_rep X.definedOver_group x = τ.atObj Y h := by
  obtain ⟨P, _, _, p, f, g, rfl, hp, he⟩ := exists_cover x
  obtain ⟨σ, hσ⟩ : p.val ∈ Set.range (evalGenerator : X.Principal.BettiAut P → _) :=
    (range_evalGenerator_betti X P).symm ▸ p.prop
  have hpost : σ.post f = τ := by
    apply injective_evalGenerator X
    rw [← hx, post_val, ← hσ]
    rfl
  erw [← hpost, Regular.evalModel_post, post_atObj]
  apply congrArg
  refine GL_ext_of_map he (fun z => ?_)
  have : σ.post (g z) = ofGroup X z := by
    apply injective_evalGenerator X
    rw [evalGenerator_ofGroup, ← of_val ℚ z, ← hp, post_val, ← hσ]
    rfl
  rw [← Regular.evalModel_post, hp, Regular.evalModel_of]
  change _ = (σ.post (g z)).atObj Y h
  rw [this]
  rfl

end RSys.GeneratedBy

namespace MHS

theorem GeneratedBy.exists_proj {M : MHS n} {N : MHS m} (h : N.GeneratedBy M) :
    ∃ (f : M.mt →* N.mt) (hf : Regular f) (hr : RationalOn ℚ (fun x => (f x).val)),
      Function.Surjective f ∧
      (∀ t x, x.val = M.action t → (f x).val = N.action t) ∧
      ∀ d (R : Type*) [CommRing R] [Algebra ℚ R] (g : M.MTAut R)
        (x : modelPoints ℚ M.mt R), x.val = M.mtEval R g →
        hf.subtype_val.evalModel hr d x = g.atObj N h := by
  rw [← M.sys_group, ← N.sys_group]
  refine ⟨h.sys.proj, h.sys.regular_proj, h.sys.rationalOn_proj, h.sys.surjective_proj, ?_, ?_⟩
  · rintro t ⟨-, hx⟩ rfl
    exact congrArg Subtype.val (h.sys.proj_T t)
  intro d R _ _ g x hx
  exact (h.sys.evalModel_rep g.toSystem x (hx.trans g.eval_toSystem.symm)).trans
    (g.atSystem_eq h.sys N.sys_hasMHS h)

/-- Every tensor subcategory of the system model comes from a single MHS. -/
theorem exists_principal {M : MHS n} {p : RSys.Pred ⊤ HT}
    (hp : p.TensorClosed) (hle : p ≤ M.sys.Principal) :
    ∃ (k : FI) (N : MHS k), N.GeneratedBy M ∧ p = N.sys.Principal := by
  obtain ⟨k, X, rfl⟩ := M.sys.singlyGenerated_principal.of_le hp hle
  have h := RSys.principal_le_principal.mp hle
  exact ⟨_, _, h.generatedBy_mhs, h.isMHS_sys.hasMHS.isomorphic_sys.principal_eq⟩

end MHS
end OAI.NumberTheory.Transcendence.Groups
