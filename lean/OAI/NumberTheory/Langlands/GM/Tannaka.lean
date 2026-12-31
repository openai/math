module

public import OAI.NumberTheory.Langlands.Generated
public import OAI.NumberTheory.Langlands.GM.Component

/-!
# Tensor automorphisms of the fiber functor
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open LAG
open scoped TensorProduct

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]
variable {G : Subgroup (Gl n k)}
variable {X Y : FRep k G}

structure IsTensorOp (t : ∀ X : FRep k G, X.Algebraic → Module.End k X) : Prop where
  natural {X Y : FRep k G} (hx : X.Algebraic) (hy : Y.Algebraic) (f : X.Hom Y) (x : X) :
    t Y hy (f x) = f (t X hx x)
  tensor {X Y : FRep k G} (hx : X.Algebraic) (hy : Y.Algebraic) (x : X) (y : Y) :
    t _ (hx.tensor hy) (x ⊗ₜ[k] y) = t X hx x ⊗ₜ[k] t Y hy y
  one : t 1 FRep.algebraic_one = 1

namespace IsTensorOp

variable {t : ∀ X : FRep k G, X.Algebraic → Module.End k X} (h : IsTensorOp t)
include h

theorem prod (hx : X.Algebraic) (hy : Y.Algebraic) (x : X) (y : Y) :
    t _ (hx.prod hy) (x,y) = (t X hx x,t Y hy y) :=
  Prod.ext (h.natural _ _ (X.fst Y) _).symm (h.natural _ _ (X.snd Y) _).symm

theorem zero_coeff (hx : X.Algebraic) (x : X) (f : X →ₗ[k] k)
    (hz : ∀ g, f (X.ρ g x) = 0) :
    f (t X hx x) = 0 := by
  let S : X.Subrep := ⟨{
    carrier := {z | ∀ g, f (X.ρ g z) = 0}
    zero_mem' := by simp
    add_mem' := by
      intro _ _ ha hb g
      rw [map_add,map_add,ha g,hb g,add_zero]
    smul_mem' := by
      intro _ _ ha g
      rw [map_smul,map_smul,ha g,smul_zero]
  }, by
    intro a z hz g
    simpa only [map_mul] using! hz (g*a)⟩
  have e := h.natural (hx.sub S) hx (X.subtype S) ⟨x,hz⟩
  change t X hx x = _ at e
  rw [e]
  simpa only [map_one] using! (t _ (hx.sub S) ⟨x,hz⟩).property 1

theorem eq_coeff (hx : X.Algebraic) (hy : Y.Algebraic)
    (x : X) (f : X →ₗ[k] k) (y : Y) (g : Y →ₗ[k] k)
    (he : ∀ a, f (X.ρ a x) = g (Y.ρ a y)) :
    f (t X hx x) = g (t Y hy y) := by
  have hz := h.zero_coeff (hx.prod hy) (x,y) (f.coprod (-g)) (fun a => by
    change f (X.ρ a x) + -g (Y.ρ a y) = 0
    rw [he,add_neg_cancel])
  rw [h.prod hx hy] at hz
  rw [← sub_eq_zero,sub_eq_add_neg]
  exact hz

omit h in
private theorem realizes (p : coord k G) :
    ∃ (X : FRep k G), X.Algebraic ∧ ∃ x : X, ∃ f : X →ₗ[k] k,
      ∀ g, p.val g = f (X.ρ g x) := by
  obtain ⟨X,hX,h'⟩ := regular_is_coeff (regular_iff_mem.mpr p.property)
  exact ⟨_,tensorGenerated_iff.mp hX,h'⟩

/-- The point induced by the tensor operator (in coordinate functions). -/
theorem augmentation :
    ∃ e : coord k G →ₐ[k] k,
      ∀ (p : coord k G) (X : FRep k G) (hx : X.Algebraic) (x : X) (f : X →ₗ[k] k),
        (∀ g, p.val g = f (X.ρ g x)) → e p = f (t X hx x) := by
  have (p : coord k G) :
      ∃ a, ∀ (X : FRep k G) (hx : X.Algebraic) (x : X) (f : X →ₗ[k] k),
        (∀ g, p.val g = f (X.ρ g x)) → a = f (t X hx x) := by
    obtain ⟨Y,hy,y,g,hg⟩ := realizes p
    exact ⟨_,fun X hx x f hf => h.eq_coeff hy hx y g x f fun a => (hg a).symm.trans (hf a)⟩
  choose e he using this
  have hc (c) : e (algebraMap k _ c) = c := by
    rw [he _ 1 FRep.algebraic_one c (LinearMap.id (R := k) (M := k)) (fun _ => rfl),h.one]
    rfl
  refine ⟨{
    toFun := e
    map_one' := by simpa using hc 1
    map_zero' := by simpa using hc 0
    commutes' := hc
    map_add' := by
      intro p q
      obtain ⟨X,hx,x,f,hf⟩ := realizes p
      obtain ⟨Y,hy,y,g,hg⟩ := realizes q
      rw [he p _ hx x f hf, he q _ hy y g hg,
        he _ _ (hx.prod hy) (x,y) (f.coprod g) (fun a => congrArg₂ _ (hf a) (hg a)),
        h.prod hx hy]
      rfl
    map_mul' := by
      intro p q
      obtain ⟨X,hx,x,f,hf⟩ := realizes p
      obtain ⟨Y,hy,y,g,hg⟩ := realizes q
      rw [he p _ hx x f hf, he q _ hy y g hg,
        he _ _ (hx.tensor hy) (x ⊗ₜ[k] y)
          ((LinearMap.mul' k k).comp (TensorProduct.map f g)) (fun a => by
            change p.val a * q.val a = _
            rw [hf,hg,FRep.ρ_tensor,TensorProduct.map_tmul,
              LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply]),
        h.tensor hx hy,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply]
  },he⟩

theorem exists_group (hc : ZClosed k (G : Set (Gl n k))) :
    ∃ g : G, ∀ (X : FRep k G) (hx : X.Algebraic), X.ρ g = t X hx := by
  let : Affine k G := hc.affine
  obtain ⟨e,he⟩ := h.augmentation
  obtain ⟨g,rfl⟩ := Affine.point_surjective e
  refine ⟨g,fun X hx => LinearMap.ext fun x => ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  rw [map_sub,sub_eq_zero]
  exact he ⟨_,(hx x f).mem⟩ X hx x f fun _ => rfl

end IsTensorOp

theorem taut_faithful : Function.Injective (taut G).ρ :=
  fun _ _ h => Subtype.ext (Units.ext (Matrix.toLin'.injective h))

open Set

variable [IsAlgClosed k]

/-- Indicator of clopen set. -/
theorem regular_indicator {A : Type*} [Coord k A] [Affine k A]
    {s : Set A} (hs : ZClosed k s) (hc : ZClosed k sᶜ) :
    Regular k (s.indicator (fun _ => (1 : k))) := by
  classical
  have h : vanIdeal k s ⊔ vanIdeal k sᶜ = ⊤ := by
    by_contra h
    obtain ⟨I,hmax,hI⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨x,rfl⟩ := exists_point_of_isMaximal hmax
    have sub {s : Set A} (hle : vanIdeal k s ≤ RingHom.ker (point k x)) :
        x ∈ zClosure k s :=
      fun f hf hz => show (⟨f,hf⟩ : coord k A) ∈ RingHom.ker (point k x) from
        hle (mem_vanIdeal.mpr hz)
    exact hc (sub (le_sup_right.trans hI)) (hs (sub (le_sup_left.trans hI)))
  obtain ⟨p,hp,q,hq,e⟩ := Submodule.mem_sup.mp
    (show (1 : coord k A) ∈ vanIdeal k s ⊔ vanIdeal k sᶜ by rw [h]; trivial)
  refine (regular_iff_mem.mpr q.property).congr fun x => ?_
  by_cases hx : x ∈ s
  · have ex := congrArg (point k x) e
    rw [map_add,mem_vanIdeal.mp hp x hx,zero_add,map_one] at ex
    rw [indicator_of_mem hx]
    exact ex
  · rw [indicator_of_notMem hx]
    exact mem_vanIdeal.mp hq x hx

variable (G) in
abbrev Components := G ⧸ (idComp k G).subgroupOf G

theorem regular_components (hc : ZClosed k (G : Set (Gl n k))) (f : Components G → k) :
    Regular k (fun g : G => f g) := by
  classical
  let : Affine k G := hc.affine
  let s := ((idComp k G).subgroupOf G : Set G)
  have hs : ZClosed k s := (zClosed_idComp hc).preimage regular_subtype_val
  have hsc : ZClosed k sᶜ := by
    have e : sᶜ = Subtype.val ⁻¹' ((G : Set (Gl n k)) \ idComp k G) :=
      Set.ext (fun g => (and_iff_right g.property).symm)
    rw [e]
    exact (zClosed_sdiff hc le_rfl).preimage regular_subtype_val
  let := Fintype.ofFinite (Components G)
  have h (i : Components G) : Regular k (fun g : G => if (g : Components G) = i then f i else 0) := by
    have hr : Regular k (fun g : G => i.out⁻¹ * g) := regular_const.mul regular_id
    refine (((regular_indicator hs hsc).comp hr).mul (regular_const (y := f i))).congr ?_
    intro g
    have he : i.out⁻¹ * g ∈ s ↔ (g : Components G) = i :=
      QuotientGroup.eq.symm.trans (by rw [show (i.out : Components G) = i from i.out_eq]; exact eq_comm)
    simp [Function.comp_apply, Set.indicator,he]
  refine (regular_finset_sum (s := Finset.univ) (fun i _ => h i)).congr ?_
  exact fun g => Fintype.sum_ite_eq _ f

/-- The component group is seen by a single module. -/
theorem detector (hc : ZClosed k (G : Set (Gl n k))) :
    ∃ X : FRep k G, X.Algebraic ∧ X.ρ.ker = (idComp k G).subgroupOf G := by
  classical
  let r : Representation k (Components G) (Components G → k) := {
    toFun := fun a => {
      toFun := fun x i => x (i*a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    map_one' := by
      refine LinearMap.ext fun x => funext fun i => ?_
      change x (i*1) = x i
      rw [mul_one]
    map_mul' := by
      intro a b
      refine LinearMap.ext fun x => funext fun i => ?_
      exact congrArg x (mul_assoc i a b).symm
  }
  refine ⟨(FRep.of r).comp (QuotientGroup.mk' _),
    fun x f => regular_components hc (fun a => f (r a x)), ?_⟩
  ext g
  change r g = 1 ↔ _
  rw [← QuotientGroup.eq_one_iff]
  constructor
  · intro h
    by_contra hn
    have e := congrFun (LinearMap.congr_fun h (Pi.single 1 1)) 1
    change Pi.single (M := fun _ : Components G => k) 1 1 (1*(g : Components G)) =
      Pi.single (M := fun _ : Components G => k) 1 1 1 at e
    simp [hn] at e
  · intro h
    rw [h,map_one]

end OAI.NumberTheory.Langlands.GM
