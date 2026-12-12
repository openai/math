module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XGlobal
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# All regular 1-forms on abelian varieties are invariant
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Module DualNumber Opposite Geo
open scoped DualNumber

variable {k : Type} [Field k] {G : AGp (Sp k)}

namespace Invariant

attribute [local instance] stalkAlgebra

variable (G) (x : G.alg.X)

local notation "A" => Stalk G x
local notation "E" => stalk G x
local notation "ptx" => stalkPt G x

/-- Invariant forms in the stalk. -/
def gen (ℓ : Dual k G.ratLie) : (E).Omega :=
  (stalkRel G x).kaehler (invariant ℓ ptx)

lemma raw_gen (ℓ : Dual k G.ratLie) :
    raw G ℓ x = (E).ι (gen G x ℓ) := rfl

lemma exists_func (v : G.ratLie) :
    ∃ L : Dual (A) (E).Omega, ∀ ℓ, L (gen G x ℓ) = algebraMap k A (ℓ v) := by
  let t := s k A
  let w := G.extend t v
  let p : G.pt (thick t) := G.liftDual t ptx + w.dualPt
  have hp : G.redDual t p = ptx := by simp [p]
  have hx : p.val.support = x := by
    rw [← p.val.support_map (red A), ← val_redDual, hp, val_stalkPt, Scheme.pt.support_ptOs]
  let q : A →+* (A)[ε] := p.val.evalOs' x hx
  have qp : (ptx).val.map q = p.val := p.val.ptOs_map_evalOs' _ _
  have qfst : (red A).comp q = .id _ := by
    apply Scheme.ptOs_map_injective x
    rw [← val_stalkPt, ← Scheme.pt.map_map, qp, ← val_redDual, hp, Scheme.pt.map_id]
  have qbase : q.comp (G.alg.π.mapOs x) = (algebraMap A _).comp (G.alg.π.mapOs x) := by
    apply Scheme.ptOs_map_injective (G.alg.π x)
    rw [← Scheme.pt.map_map, ← Scheme.pt.map_map, ← Scheme.pt_ptOs, ← val_stalkPt,
      ← Scheme.pt.pt_map, qp, pt.property, pt.property]
  have fst (a : A) : (q a).fst = a := DFunLike.congr_fun qfst a
  have d : (E).IsOrd (RingHom.id A) (fun a => (q a).snd) :=
    { add := by simp
      mul := fun y z => by
        rw [map_mul, TrivSqZeroExt.snd_mul, fst, fst, op_smul_eq_smul]
        rfl
      const := by
        rintro _ ⟨a,rfl⟩
        change (q (G.alg.π.mapOs x a)).snd = _
        erw [← RingHom.comp_apply, qbase]; rfl
      chain := False.elim }
  obtain ⟨τ,h⟩ := d.rel_lift (LogSch.unitsMap_strict G.alg.π x)
  refine ⟨h.lift, fun ℓ => ?_⟩
  have hq : (s k A).map q = thick t := by
    rw [← (ptx).property, ← Scheme.pt.pt_map, qp, pt.property]
  refine (eval_invariant ℓ ptx (h.lift.comp (stalkRel G x).kaehler) q hq ?_).trans ?_
  · intro a
    erw [LinearMap.comp_apply, Relative.kaehler_D, Diff.IsDeriv.lift_dx]
    exact TrivSqZeroExt.ext (fst a) rfl
  · have e : G.map _ hq ptx = p := pt.ext (by rw [val_map, qp])
    rw [e]
    simp [p,w,t,s]

-- Linear algebra convenience lemma
private lemma exists_coords {n : ℕ} {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Basis (Fin n) R V)
    (g : Fin n → V)
    (h : ∀ i, ∃ L : Dual R V, ∀ j, L (g j) = if j = i then 1 else 0) :
    ∃ b : Basis (Fin n) R V, ∀ j, b j = g j := by
  choose L hL using h
  let p := LinearMap.pi L
  let d := Pi.basisFun R (Fin n)
  have pg (j) : p (g j) = d j := by
    funext i
    simpa [p,d, Pi.single_apply, eq_comm] using hL i j
  have s : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    refine top_unique ?_
    rw [← d.span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ⟨_,pg i⟩)
  have inj := Module.End.injective_of_surjective R _ (f := p.comp b.equivFun.symm.toLinearMap)
    (s.comp b.equivFun.symm.surjective)
  let e := LinearEquiv.ofBijective p
    ⟨by
      intro x y
      obtain ⟨x,rfl⟩ := b.equivFun.symm.surjective x
      obtain ⟨y,rfl⟩ := b.equivFun.symm.surjective y
      exact fun h => congrArg _ (inj h), s⟩
  exact ⟨d.map e.symm, fun i => by rw [Basis.map_apply]; exact e.symm_apply_eq.mpr (pg i).symm⟩

lemma exists_genBasis (h : G.Good) (b : Basis (Fin G.dim) k G.ratLie) :
    ∃ d : Basis (Fin G.dim) A (E).Omega, ∀ j, d j = gen G x (b.coord j) := by
  have := h.smooth
  have := h.geo
  have := GeometricallyConnected.connectedSpace_of_subsingleton G.alg.π
  have hd : G.alg.π.rdim x = G.dim := by
    exact_mod_cast (G.alg.π.rdim_eq_dim x).trans h.topologicalKrullDim
  have hex : Nonempty (Basis (Fin (G.alg.π.rdim x)) A (E).Omega) :=
    (fam G).exists_strict_basis (LogSch.unitsMap_strict G.alg.π x) (G.alg.π.smoothAt x)
  rw [hd] at hex
  apply exists_coords hex.some
  intro i
  obtain ⟨L,hL⟩ := exists_func G x (b i)
  exact ⟨L, fun j => by rw [hL]; simp [Finsupp.single_apply, eq_comm]⟩

lemma expansion (h : G.Good) (w : ((NΓ k).obj (op G.alg)).E 1)
    (b : Basis (Fin G.dim) k G.ratLie) :
    ∃ c : Fin G.dim → G.alg.X.Raw, (∀ i, G.alg.X.RegOn Set.univ (c i)) ∧
      (fam G).rawVal 1 w = ∑ i, (fam G).rawOf (c i) * raw G (b.coord i) := by
  have atstalk (x : G.alg.X) :
      ∃ c : Fin G.dim → Stalk G x, ∀ r : Fin G.dim → G.alg.X.Raw,
        (fam G).rawVal 1 w x = (∑ i, (fam G).rawOf (r i) * raw G (b.coord i)) x ↔
        c = (fun i => r i x) := by
    obtain ⟨d,hd⟩ := exists_genBasis G x h b
    obtain ⟨v,hv⟩ := (stalk G x).gen.surjective
      ⟨_,(fam G).rawVal_deg w x⟩
    refine ⟨d.repr v, fun r => ?_⟩
    have ew : (stalk G x).ι v = (fam G).rawVal 1 w x := by
      change ((stalk G x).gen v).val = _
      rw [hv]
    have er : (stalk G x).ι (∑ i, r i x • d i) =
        (∑ i, (fam G).rawOf (r i) * raw G (b.coord i)) x := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Diff.smul_def, hd]
      rfl
    rw [← er, ← ew, (stalk G x).ι_injective.eq_iff]
    exact d.equivFun.injective.eq_iff.symm.trans
      (by rw [Basis.equivFun_apply, Basis.equivFun_apply, d.repr_sum_self])
  choose c hc using atstalk
  refine ⟨fun i x => c x i, ?_, funext fun x => (hc x _).mpr rfl⟩
  intro i x _
  choose r hr he using fun j => G.alg.X.exists_regAt (c x j)
  have hr' : (fam G).RawRegAt x (∑ j, (fam G).rawOf (r j) * raw G (b.coord j)) :=
    Sheets.regAt_sum (fun j _ => Sheets.RegAt.mul
      (LogFam.regAt_rawOf (fam G) (hr j)) (raw_reg G _ (Set.mem_univ x)))
  apply (hr i).congr
  have h := Sheets.RegAt.eventuallyEq ((fam G).rawVal_reg w (Set.mem_univ x)) hr'
    ((hc x r).mpr (funext he).symm)
  exact h.mono fun y hy => (congrFun ((hc y r).mp hy) i).symm

end Invariant

lemma Good.constant_regular (h : G.Good) [UniversallyClosed G.alg.π]
    {a : G.alg.X.Raw} (ha : G.alg.X.RegOn Set.univ a) :
    ∃ c : k, a = G.alg.π.spCoord c := by
  have := h.smooth
  have := h.geo
  have := GeometricallyConnected.connectedSpace_of_subsingleton G.alg.π
  have := G.alg.π.isIntegral_of_smooth
  let z := (0 : G.ratPt).val
  have hz : Function.Injective (z.eval.comp G.alg.X.toSpecΓ.spCoord) := by
    let := (isField_of_universallyClosed k G.alg.π).toField
    exact RingHom.injective _
  refine ⟨z.eval a, ?_⟩
  have hl {b : G.alg.X.Raw} (hb : G.alg.X.RegOn Set.univ b) :
      ∃ s, G.alg.X.toSpecΓ.spCoord s = b := by
    obtain ⟨s,hs⟩ := Scheme.RegOn.exists_section (U := ⊤) hb
    exact ⟨s,funext fun x => (Scheme.Hom.spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  obtain ⟨s,hs⟩ := hl ha
  obtain ⟨t,ht⟩ := hl (b := G.alg.π.spCoord (z.eval a)) (fun _ _ => G.alg.π.regAt_spCoord ..)
  rw [← ht, ← hs]
  apply congrArg
  apply hz
  simp [hs,ht,z]

open Invariant
attribute [local instance] stalkAlgebra

lemma invariantForm_injective (G : AGp (Sp k)) :
    Function.Injective G.invariantForm := by
  intro a b hab
  refine LinearMap.ext fun v => ?_
  let x := (0 : G.ratPt).val.support
  obtain ⟨L,hL⟩ := exists_func G x v
  apply (algebraMap k (Stalk G x)).injective
  rw [← hL, ← hL]
  apply congrArg
  apply (stalk G x).ι_injective
  rw [← raw_gen, ← raw_gen, ← rawVal_invariantForm, ← rawVal_invariantForm, hab]

lemma Good.invariantForm_bijective (h : G.Good) [UniversallyClosed G.alg.π] :
    Function.Bijective G.invariantForm := by
  refine ⟨G.invariantForm_injective, fun w => ?_⟩
  let b : Basis (Fin G.dim) k G.ratLie := Module.finBasis k _
  obtain ⟨f,hf,e⟩ := expansion G h w b
  choose a ha using fun i => h.constant_regular (hf i)
  refine ⟨∑ i, a i • b.coord i, ?_⟩
  apply (fam G).rawVal_injective
  rw [map_sum, map_sum, e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ha]
  funext x
  rw [rawVal_smul, rawVal_invariantForm, Diff.smul_def, algebraMap_stalk]
  rfl

lemma AbVar.invariantForm_bijective (h : G.AbVar) :
    Function.Bijective G.invariantForm := by
  have := h.proper
  exact h.toGood.invariantForm_bijective

end OAI.NumberTheory.Transcendence.AGp
