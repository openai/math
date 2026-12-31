module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Voice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Fold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalSections

/-! Pullback on global forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

variable [Points k] [Points l] {e : Retag k l} {neg : Bool}

@[simp] lemma twist_twice (s : Bool) (z : ℂ) : twist s (twist s z) = z := by
  cases s <;> simp [twist]

namespace Voice
variable (v : Voice e neg)

section
variable {R S : CommAlgCat.{0} k} {d : Deco (e.al R)} {d' : Deco (e.al S)}

lemma symm_natural {f} (h : (e.deco d).Hom (e.deco d') f) (x) :
    (v.omega d').symm ((e.deco_hom.mp h).omap x) = h.omap ((v.omega d).symm x) := by
  apply (v.omega d').injective
  rw [LinearEquiv.apply_symm_apply, v.natural, LinearEquiv.apply_symm_apply]

lemma symm_smul (z x) :
    (v.omega d).symm (z • x) = twist neg z • (v.omega d).symm x := by
  apply (v.omega d).injective
  rw [LinearEquiv.apply_symm_apply, v.smul, twist_twice, LinearEquiv.apply_symm_apply]

end

variable {D : Display l} (U : Deco.Family D)

def fold : Fold (e.family U).O U.O where
  cast _ := (v.omega _).toEquiv
  natural f := v.natural ((e.family U).hom f)

def down : Γₘ U.O ≃+ Γₘ (e.family U).O where
  toEquiv := Equiv.ofBijective _ (v.fold U).bijective
  map_add' _ _ := Γₘ.ext fun _ => map_add (v.omega _).symm _ _

lemma down_app (x X) :
    v.omega _ ((v.down U x).app X) = x.app ((e.visit D).obj X) :=
  (v.fold U).cast_app x X

lemma down_smul (z x) : v.down U (z • x) = twist neg z • v.down U x :=
  Γₘ.ext fun _ => v.symm_smul ..

lemma down_small (x) :
    (e.family U).GlobalSmall (fun i => v.down U (x i)) ↔ U.GlobalSmall x := by
  unfold Deco.Family.GlobalSmall
  refine all_of (e.visit_reindex D).obj.2 fun X => ?_
  refine (v.small (U.dec ((e.visit D).obj X)) _).trans ?_
  rw [funext (fun i => v.down_app U (x i) X)]

lemma down_pull {D'} {U' : Deco.Family D'} {F} (h : U.Mapping U' F) (x) :
    v.down U' (h.gpull x) = (e.family_mapping h).gpull (v.down U x) :=
  Γₘ.ext fun X => v.symm_natural ((e.family_mapping h) X) _

end Voice

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
