module

public import OAI.NumberTheory.Langlands.SmRep.InductionBasic
public import OAI.NumberTheory.Langlands.SmRep.Twists

/-!
# Induction and twists
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable [IsTopologicalGroup G]
variable (π : SmRep H) (f : H →ₜ* G)

/-- Induction commutes with conjugation. -/
def indConjugate : (π.conjugate.ind f).Iso (π.ind f).conjugate where
  toFun v := (π.ind f).unbar.symm (π.mkInd f
    (fun g => π.unbar (π.conjugate.evalInd f g v))
    (by intro h g; rw [evalInd_mul, unbar_ρ])
    ((π.conjugate.smooth_ind f v).mono fun _ h g => congrArg π.unbar (h g)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := π.conjugate.mkInd f
    (fun g => π.unbar.symm (π.evalInd f g ((π.ind f).unbar v)))
    (by intro h g; rw [evalInd_mul]; rfl)
    ((π.smooth_ind f ((π.ind f).unbar v)).mono fun _ h g => congrArg π.unbar.symm (h g))
  left_inv _ := rfl
  right_inv _ := rfl
  comm' _ _ := rfl

lemma evalInd_indConjugate (v : π.conjugate.ind f) (g : G) :
    π.evalInd f g ((π.ind f).unbar (π.indConjugate f v)) =
      π.unbar (π.conjugate.evalInd f g v) := rfl

lemma evalInd_indConjugate_symm (v : (π.ind f).conjugate) (g : G) :
    π.conjugate.evalInd f g ((π.indConjugate f).symm v) =
      π.unbar.symm (π.evalInd f g ((π.ind f).unbar v)) := rfl

def cindConjugate : (π.conjugate.cind f).Iso (π.cind f).conjugate where
  toFun v := (π.cind f).unbar.symm
    ⟨(π.ind f).unbar (π.indConjugate f v.val),
      (mem_compactSub _).mpr ((boundedMod_cind v).mono fun _ h e => h (congrArg π.unbar e))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    let w := (π.cind f).unbar v
    ⟨(π.indConjugate f).symm ((π.ind f).unbar.symm w.val),
      (mem_compactSub _).mpr ((boundedMod_cind w).mono
        fun _ h e => h (congrArg π.unbar.symm e))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  comm' _ _ := rfl

lemma evalCind_cindConjugate (v : π.conjugate.cind f) (g : G) :
    π.evalCind f g ((π.cind f).unbar (π.cindConjugate f v)) =
      π.unbar (π.conjugate.evalCind f g v) := rfl

lemma evalCind_cindConjugate_symm (v : (π.cind f).conjugate) (g : G) :
    π.conjugate.evalCind f g ((π.cindConjugate f).symm v) =
      π.unbar.symm (π.evalCind f g ((π.cind f).unbar v)) := rfl

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]
variable [IsTopologicalGroup H] [T2Space H] [TotallyDisconnectedSpace H] [LocallyCompactSpace H]
variable (χ : G →ₜ* ℂˣ)

def twistIndMap : ((π.ind f).twist χ).Hom ((π.twist (χ.comp f)).ind f) where
  toFun v := (π.twist (χ.comp f)).mkInd f
    (fun g => (χ g : ℂ) • π.evalInd f g v)
    (by
      intro h g
      rw [map_mul, Units.val_mul, mul_smul, evalInd_mul, twist_ρ, map_smul]
      rfl)
    (by
      filter_upwards [π.smooth_ind f v, eventually_eq_one_char χ] with k hk hek
      intro g
      rw [map_mul, hek, mul_one, hk])
  map_add' v w := (π.twist _).ext_ind f fun g => by
    rw [evalInd_mkInd, map_add, smul_add]
    rfl
  map_smul' c v := (π.twist _).ext_ind f fun g => by
    rw [evalInd_mkInd, map_smul, smul_comm]
    rfl
  comm' g v := (π.twist _).ext_ind f fun x => by
    change (χ x : ℂ) • π.evalInd f x (((π.ind f).twist χ).ρ g v) =
      (χ (x * g) : ℂ) • π.evalInd f (x * g) v
    rw [twist_ρ, map_smul, evalInd_ρ, map_mul, Units.val_mul, mul_smul]

def untwistInd (v : (π.twist (χ.comp f)).ind f) : π.ind f :=
  π.mkInd f (fun g => (χ g : ℂ)⁻¹ • (π.twist (χ.comp f)).evalInd f g v)
    (by
      intro h g
      rw [map_mul, Units.val_mul, mul_inv_rev, mul_smul, evalInd_mul, twist_ρ,
        show χ.comp f h = χ (f h) from rfl, inv_smul_smul₀ (Units.ne_zero _), map_smul])
    (by
      filter_upwards [(π.twist _).smooth_ind f v, eventually_eq_one_char χ] with k hk hek
      intro g
      rw [map_mul, hek, mul_one, hk])

/-- Induction commutes with twisting. -/
def indTwist : ((π.twist (χ.comp f)).ind f).Iso ((π.ind f).twist χ) :=
  Iso.symm {
    __ := (π.twistIndMap f χ).toLinearMap
    invFun := π.untwistInd f χ
    left_inv := fun v => π.ext_ind f fun g =>
      inv_smul_smul₀ (Units.ne_zero (χ g)) (π.evalInd f g v)
    right_inv := fun v => (π.twist _).ext_ind f fun g =>
      smul_inv_smul₀ (Units.ne_zero (χ g)) ((π.twist _).evalInd f g v)
    comm' := (π.twistIndMap f χ).comm }

lemma evalInd_indTwist (v : (π.twist (χ.comp f)).ind f) (g : G) :
    π.evalInd f g (π.indTwist f χ v) =
      (χ g : ℂ)⁻¹ • (π.twist (χ.comp f)).evalInd f g v := rfl

lemma evalInd_indTwist_symm (v : π.ind f) (g : G) :
    (π.twist (χ.comp f)).evalInd f g ((π.indTwist f χ).symm v) =
      (χ g : ℂ) • π.evalInd f g v := rfl

def cindTwist : ((π.twist (χ.comp f)).cind f).Iso ((π.cind f).twist χ) where
  toFun v := ⟨π.indTwist f χ v.val,
    (mem_compactSub _).mpr ((boundedMod_cind v).mono fun g hg e => hg (by
      rw [evalInd_indTwist]
      exact (congrArg _ e).trans (smul_zero _)))⟩
  map_add' v w := Subtype.ext (map_add (π.indTwist f χ) v.val w.val)
  map_smul' c v := Subtype.ext (map_smul (π.indTwist f χ) c v.val)
  invFun v := ⟨(π.indTwist f χ).symm v.val,
    (mem_compactSub _).mpr ((boundedMod_cind (π := π) v).mono fun g hg e => hg (by
      rw [evalInd_indTwist_symm]
      exact (congrArg _ e).trans (smul_zero _)))⟩
  left_inv v := Subtype.ext ((π.indTwist f χ).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((π.indTwist f χ).apply_symm_apply v.val)
  comm' g v := Subtype.ext ((π.indTwist f χ).comm g v.val)

lemma evalCind_cindTwist (v : (π.twist (χ.comp f)).cind f) (g : G) :
    π.evalCind f g (π.cindTwist f χ v) =
      (χ g : ℂ)⁻¹ • (π.twist (χ.comp f)).evalCind f g v := rfl

lemma evalCind_cindTwist_symm (v : π.cind f) (g : G) :
    (π.twist (χ.comp f)).evalCind f g ((π.cindTwist f χ).symm v) =
      (χ g : ℂ) • π.evalCind f g v := rfl

end OAI.NumberTheory.Langlands.SmRep
