module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.Restriction
public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.Panels
public import OAI.NumberTheory.Langlands.PTensor.Separates
import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.BoundAverage

/-!
# Capstones for quotient invariant spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.RAct

open Set
variable {G H : Type} [Group G] [Group H]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
open PTensor

@[ext] lemma ext {a b : RAct G E} (h : ∀ g x, a g x = b g x) : a = b := by
  cases a; cases b
  congr
  exact funext fun g => ContinuousLinearMap.ext (h g)

lemma Wood.transport {a : RAct G E} {b : RAct G F} (h : a.Wood)
    (e : E ≃L[ℂ] F) (he : ∀ g x, e (a g x) = b g (e x)) : b.Wood := by
  intro P pane add
  let u (s : E →L[ℂ] E) := (e.toContinuousLinearMap.comp s).comp
    e.symm.toContinuousLinearMap
  have apply (s x) : u s x = e (s (e.symm x)) := rfl
  rw [show ContinuousLinearMap.id ℂ F = u (.id _ _) by ext; simp [u]]
  refine h (fun s => P (u s)) (fun χ s hs => pane χ _ ⟨?_,?_⟩) (fun s t hs ht => ?_)
  · intro g x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [apply,apply, ← he, ← he,e.symm_apply_apply,e.symm_apply_apply,hs.comm]
  · intro x
    simpa only [twist_run,apply,map_smul,he] using (hs.tight (e.symm x)).map e.continuous
  · rw [show u (s+t) = u s + u t by ext; simp [apply]]
    exact add _ _ hs ht

variable [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace E] in
lemma ker_tensor [Finite H] [FiniteDimensional ℂ E]
    (a : RAct G E) (b : RAct G F) (f : G →* H)
    (h : (b.res f.ker.subtype).Wood) :
    (a.tensor b).Tame ∧ (a.Semisimple → (a.tensor b).Spots) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨t,k⟩ := (a.tensor b).of_cover (cover_ker f)
    (tensor_tame (a.res _) h)
  exact ⟨t, fun ha => k (tensor_spots ha.res h)⟩

omit [CompleteSpace F] in
/-- For a nondegenerate pairing, nondegeneracy on fixed vectors.
One direction; reverse using flip. -/
lemma find_fixed {a : RAct G E} {b : RAct G F} (t : a.Tame) (s : a.Spots)
    (p : F →L[ℂ] E →L[ℂ] ℂ)
    (hp : ∀ g x y, p (b g x) (a g y) = p x y)
    (x) (hx : ∀ g, b g x = x)
    (h : ∃ y, p x y ≠ 0) :
    ∃ y, (∀ g, a g y = y) ∧ p x y ≠ 0 := by
  by_contra! k
  exact h.choose_spec (t.detects s (p x) (fun g y => by simpa [hx] using hp g x y) k _)

variable (a : RAct G E) (b : RAct H F)

/-- External tensor product. -/
def external : RAct (G × H) (E ⊗π[ℂ] F) :=
  (a.res (MonoidHom.fst G H)).tensor (b.res (MonoidHom.snd G H))

omit [CompleteSpace E] [CompleteSpace F] in
lemma external_run (g) : a.external b g = map (a g.1) (b g.2) := rfl

def fixed : Submodule ℂ E where
  carrier := {x | ∀ g, a g x = x}
  zero_mem' := by intro; simp
  add_mem' hx hy g := by rw [map_add,hx,hy]
  smul_mem' _ _ hx g := by rw [map_smul,hx]

omit [CompleteSpace E] in
lemma closed_fixed : IsClosed (a.fixed : Set E) := by
  change IsClosed {x | ∀ g, a g x = x}
  rw [ofPred_forall]
  exact isClosed_iInter fun g => isClosed_eq (a g).continuous continuous_id

instance : CompleteSpace a.fixed := a.closed_fixed.completeSpace_coe

variable {a b}

lemma fixed_map {z} (hz : z ∈ (a.external b).fixed)
    (h : Separates ℂ E)
    (p : E →L[ℂ] E) (q : F →L[ℂ] F)
    (hp : ∀ x ∈ a.fixed, p x = x)
    (hq : ∀ y ∈ b.fixed, q y = y) :
    map p q z = z := by
  have u : map (ContinuousLinearMap.id ℂ E) q z = z := by
    refine h fun l => ?_
    rw [leftSlice_map,ContinuousLinearMap.comp_id]
    refine hq _ fun g => ?_
    have e := congrArg (leftSlice l) (hz (1,g))
    rw [external_run,leftSlice_map,show a (1,g).1 = .id _ _ from
      ContinuousLinearMap.ext a.start,ContinuousLinearMap.comp_id] at e
    exact e
  refine Eq.trans (h.right fun l => ?_) u
  rw [rightSlice_map,rightSlice_map,ContinuousLinearMap.id_apply]
  refine hp _ fun g => ?_
  have e := congrArg (rightSlice (l.comp q)) (hz (g,1))
  rw [external_run,rightSlice_map,show b (g,1).2 = .id _ _ from
    ContinuousLinearMap.ext b.start,ContinuousLinearMap.comp_id] at e
  exact e

lemma retract (h : a.Tame) :
    ∃ p : E →L[ℂ] a.fixed, ∀ x ∈ a.fixed, (p x).val = x :=
  let ⟨p,h,f,_⟩ := h.project
  ⟨p.codRestrict _ h, f⟩

/-- External product of invariants. -/
lemma product (ha : a.Tame) (hb : b.Tame) (h : Separates ℂ E) :
    ∃ e : a.fixed ⊗π[ℂ] b.fixed ≃L[ℂ] (a.external b).fixed,
      ∀ x y, (e (x ⊗πₜ[ℂ] y)).val = x.val ⊗πₜ[ℂ] y.val := by
  obtain ⟨p,hp⟩ := retract ha
  obtain ⟨q,hq⟩ := retract hb
  let i := map a.fixed.subtypeL b.fixed.subtypeL
  have hi (z) : i z ∈ (a.external b).fixed := by
    induction z with
    | closed => exact (a.external b).closed_fixed.preimage i.continuous
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul x y =>
      intro g
      simp [i,external_run,x.prop _,y.prop _]
  refine ⟨ContinuousLinearEquiv.equivOfInverse' (i.codRestrict _ hi)
    ((map p q).comp (a.external b).fixed.subtypeL) ?_ ?_,?_⟩
  · refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change (i.comp (map p q)) x.val = x.val
    dsimp only [i]
    rw [← map_comp]
    exact fixed_map x.prop h _ _ hp hq
  · change (map p q).comp (map _ _) = _
    rw [← map_comp,
      show p.comp a.fixed.subtypeL = .id _ _ from
        ContinuousLinearMap.ext fun x => Subtype.ext (hp _ x.prop),
      show q.comp b.fixed.subtypeL = .id _ _ from
        ContinuousLinearMap.ext fun x => Subtype.ext (hq _ x.prop),map_id]
  · exact fun x y => map_tmul _ _ _ _


omit [CompleteSpace E] [CompleteSpace F] in
lemma fixed_transport {b : RAct G F} (e : E ≃L[ℂ] F)
    (h : ∀ g x, e (a g x) = b g (e x)) :
    ∃ t : a.fixed ≃L[ℂ] b.fixed, ∀ x, (t x).val = e x.val := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse'
    (e.toContinuousLinearMap.restrict ?_) (e.symm.toContinuousLinearMap.restrict ?_)
    (ContinuousLinearMap.ext fun x => Subtype.ext (e.apply_symm_apply _))
    (ContinuousLinearMap.ext fun x => Subtype.ext (e.symm_apply_apply _)),fun _ => rfl⟩
  · intro x hx g
    change b g (e x) = _
    rw [← h,hx g]; rfl
  · intro x hx g
    apply e.injective
    change e (a g (e.symm x)) = e (e.symm x)
    rw [h,e.apply_symm_apply,hx g]

end OAI.NumberTheory.Langlands.HeckeLFunctions.RAct
