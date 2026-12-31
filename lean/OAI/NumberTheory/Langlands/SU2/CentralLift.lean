module

public import OAI.NumberTheory.Langlands.SU2Basic
public import OAI.NumberTheory.Langlands.CompactBasic
import OAI.NumberTheory.Langlands.SU2.Integrate
import OAI.NumberTheory.Langlands.SU2.Torus
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Centralizing lifts of SU(2) through compact kernels
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace SU2

open LieAlg Topology Function

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Lift centralizing the whole kernel. -/
structure IsCentralLift (q : G →ₜ* H) (p : SU2 →ₜ* H) (f : SU2 →ₜ* G) : Prop where
  proj (x) : q (f x) = p x
  comm (x y) : q y = 1 → Commute (f x) y

open scoped commutatorElement in
theorem IsCentralLift.unique {q : G →ₜ* H} {p : SU2 →ₜ* H}
    {f g : SU2 →ₜ* G} (hf : IsCentralLift q p f) (hg : IsCentralLift q p g) :
    f = g := by
  ext u
  obtain ⟨a,b,rfl⟩ := exists_commutator u
  simp only [commutatorElement_def, map_mul, map_inv]
  have hz x : q ((f x)⁻¹ * g x) = 1 := by rw [map_mul,map_inv,hf.proj,hg.proj,inv_mul_cancel]
  have swap (x : SU2) (y : G) (h : Commute y ((f x)⁻¹ * g x)) :
      f x * y * (f x)⁻¹ = g x * y * (g x)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, h.eq, ← mul_assoc, mul_inv_cancel_left]
  rw [mul_assoc, mul_assoc, ← mul_assoc (f b),
    swap b _ ((hf.comm a _ (hz b)).inv_left), ← mul_assoc, ← mul_assoc,
    swap a _ (hg.comm b _ (hz a))]

open scoped RealInnerProductSpace

variable [IsCompactLie H]

private theorem lie_case [IsCompactLie G] (q : G →ₜ* H) (hq : Surjective q) (p : SU2 →ₜ* H) :
    ∃ f, IsCentralLift q p f := by
  let W := (LieAlg.map q).toLinearMap.ker
  have sur x : ∃ y ∈ Wᗮ, LieAlg.map q y = x := by
    obtain ⟨v,rfl⟩ := map_surjective q hq x
    have : v ∈ W ⊔ Wᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; exact Submodule.mem_top
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp this
    exact ⟨b,hb,by rw [map_add,show LieAlg.map q a = 0 from ha,zero_add]⟩
  choose s sm sp using sur
  have eq x y (hm : y ∈ Wᗮ) (h : LieAlg.map q y = x) : s x = y :=
    sub_eq_zero.mp (inner_self_eq_zero.mp
      (Wᗮ.sub_mem (sm x) hm _ (show LieAlg.map q (s x - y) = 0 by rw [map_sub,sp,h,sub_self])))
  let S : LieAlg H →ₗ⁅ℝ⁆ LieAlg G :=
    { toFun := s
      map_add' := fun x y => eq _ _ (Wᗮ.add_mem (sm x) (sm y)) (by rw [map_add,sp,sp])
      map_smul' := fun t x => eq _ _ (Wᗮ.smul_mem t (sm x)) (by rw [map_smul,sp]; rfl)
      map_lie' := by
        intro x y
        refine eq _ _ ?_ (by rw [LieHom.map_lie,sp,sp])
        intro z hz
        rw [← inner_lie]
        exact sm y _ (show LieAlg.map q ⁅z, s x⁆ = 0 by
          rw [LieHom.map_lie,show LieAlg.map q z = 0 from hz,zero_lie]) }
  obtain ⟨f,hf⟩ := exists_integral (S.comp (LieAlg.map p))
  refine ⟨f,⟨?_,?_⟩⟩
  · rintro u
    obtain ⟨x,rfl⟩ := exp_surjective u
    rw [← exp_map, ← exp_map, hf, ← exp_map]
    exact congrArg exp (sp _)
  · intro u g hg
    obtain ⟨x,rfl⟩ := exp_surjective u
    rw [← exp_map,hf]
    rw [Commute, SemiconjBy, ← eq_mul_inv_iff_mul_eq, ← exp_Ad]
    refine congrArg exp (eq (LieAlg.map p x) (Ad g (s _)) ?_ ?_)
    · intro z hz
      obtain ⟨z,rfl⟩ := (Ad g).surjective z
      change ⟪Ad g z,_⟫ = 0
      rw [inner_Ad_Ad]
      change LieAlg.map q (Ad g z) = 0 at hz
      rw [map_Ad,hg,Ad_one] at hz
      exact sm _ _ hz
    · rw [map_Ad,hg,Ad_one,sp]; rfl

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

open LieQuotient

/-- SU(2) lifting. Used in Proposition fc:local:lift.
Finite levels: split Lie algebra orthogonally, integrate. The centralization
condition uniquely determines the lift by perfectness, so compatibility and
naturality are automatic. -/
theorem exists_isCentralLift (q : G →ₜ* H) (hq : Surjective q) (p : SU2 →ₜ* H) :
    ∃ f, IsCentralLift q p f := by
  let I := Set.Ici (ofHom q)
  let Q (i : I) := i.1.lift q (le_iff.mp i.property)
  have P (i : I) x : Q i (i.1.proj x) = q x := lift_proj ..
  have sur i : Surjective (Q i) := fun y =>
    (hq y).elim fun x hx => ⟨_, (P i x).trans hx⟩
  choose f hf using fun i => lie_case _ (sur i) p
  have compat (i j : I) (h : i.1 ≤ j.1) x :
      projOfLE h (f j x) = f i x := by
    have sq y : Q i (projOfLE h y) = Q j y := by
      obtain ⟨_,rfl⟩ := j.1.proj_surjective y
      rw [projOfLE_proj, P, P]
    have e : f i = (projOfLE h).comp (f j) := by
      refine (hf i).unique ⟨fun u => (sq _).trans ((hf j).proj u), fun u y hy => ?_⟩
      obtain ⟨y,rfl⟩ := projOfLE_surjective h y
      rw [sq] at hy
      exact ((hf j).comm u _ hy).map (projOfLE h)
    rw [e]; rfl
  have exists_lift x : ∃ y, ∀ i : I, i.1.proj y = f i x := by
    let t (i : I) := {y | i.1.proj y = f i x}
    have cl i : IsClosed (t i) := isClosed_eq (map_continuous _) continuous_const
    have anti : Antitone t := by
      intro i j h y hy
      exact (projOfLE_proj h y).symm.trans
        ((congrArg (projOfLE h) hy).trans (compat i j h x))
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      t anti.directed_ge (fun i => i.1.proj_surjective _) (fun i => (cl i).isCompact) cl
    exact ⟨_,Set.mem_iInter.mp hy⟩
  choose g hg using exists_lift
  have ext (x y : G) (h : ∀ i : I, i.1.proj x = i.1.proj y) : x = y := by
    by_contra hn
    obtain ⟨j,hj⟩ := separates hn
    let i : I := ⟨ofHom q ⊔ j, show ofHom q ≤ _ from le_sup_left⟩
    apply hj
    have hji : j ≤ i.1 := le_sup_right
    rw [← projOfLE_proj hji, h, projOfLE_proj]
  have emb : IsEmbedding (fun x => (fun i : I => i.1.proj x)) :=
    ((continuous_pi fun _ => map_continuous _).isClosedEmbedding
      (fun x y h => ext x y (congrFun h))).isEmbedding
  let F : SU2 →ₜ* G :=
    { toFun := g
      map_one' := ext _ _ fun i => by rw [hg, map_one, map_one]
      map_mul' := fun _ _ => ext _ _ fun i => by rw [hg, map_mul, map_mul, hg, hg]
      continuous_toFun := emb.continuous_iff.mpr (continuous_pi fun i =>
        (map_continuous (f i)).congr fun x => (hg x i).symm) }
  refine ⟨F,⟨fun x => ?_, fun x y hy => ext _ _ fun i => ?_⟩⟩
  · change q (g x) = _
    rw [← P ⊥, hg, (hf _).proj]
  · rw [map_mul, map_mul, show F x = g x from rfl, hg]
    exact (hf i).comm _ _ ((P i y).trans hy)

end OAI.NumberTheory.Langlands.SU2
