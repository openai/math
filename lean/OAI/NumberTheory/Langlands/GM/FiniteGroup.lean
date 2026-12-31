module

public import OAI.NumberTheory.Langlands.GM.NF
public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# A splitting field for a finite group
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open Set

variable {k A : Type} [Field k] [Group A]

/-- Optimize a vector not killed by a morphism, so the cyclic span misses the
kernel. Take combinations over E. -/
def FiniteSplit (E : Subfield k) (A : Type) [Group A] : Prop :=
  ∀ (X Y : FRep k A) (f : X.Hom Y) (v), f v ≠ 0 →
    ∀ S : Set X, (∀ a, X.ρ a v ∈ S) →
      0 ∈ S → (∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) → (∀ a ∈ E, ∀ x ∈ S, a • x ∈ S) →
      ∃ u ∈ S, f u ≠ 0 ∧ InjOn f (Submodule.span k (range fun a => X.ρ a u))

theorem FiniteSplit.mono {E E' : Subfield k} (h : FiniteSplit E A) (he : E ≤ E') :
    FiniteSplit E' A :=
  fun X Y f v hv S hs hz ha hm => h X Y f v hv S hs hz ha (fun a hx => hm a (he hx))

private def Piece (X : FRep k A) (x : X) : Prop :=
  ∃ R : FRep k A, R.Simple ∧ ∃ g : R.Hom X, x ∈ range g

private theorem pieces {Y : FRep k A} (h : Y.Semisimple) (y : Y) :
    ∃ l : List Y, l.sum = y ∧ ∀ x ∈ l, Piece Y x := by
  suffices ∀ Z : FRep k A, Z.Semisimple → ∀ (f : Z.Hom Y) (z : Z),
      ∃ l : List Y, l.sum = f z ∧ ∀ x ∈ l, Piece Y x from this _ h Y.idHom y
  intro Z hz
  apply hz.induction (P := fun Z => ∀ (f : Z.Hom Y) (z : Z),
    ∃ l : List Y, l.sum = f z ∧ ∀ x ∈ l, Piece Y x)
  · rintro X X' ⟨e⟩ ih f x
    obtain ⟨x,rfl⟩ := e.surjective x
    exact ih (f.comp e.toIntertwiningMap) x
  · intro f x
    exact ⟨[],by rw [show x = 0 from rfl,map_zero]; rfl, by simp⟩
  · rintro R X s _ ih f ⟨r,x⟩
    obtain ⟨l,he,hp⟩ := ih (f.comp (R.inr X)) x
    refine ⟨f (r,0) :: l,?_,List.forall_mem_cons.mpr ⟨⟨R,s,f.comp (R.inl X),r,rfl⟩, hp⟩⟩
    rw [List.sum_cons,he]
    change f (r,0) + f (0,x) = _
    rw [← map_add]
    exact congrArg f (Prod.ext (add_zero _) (zero_add _))

private theorem Piece.inj {X Y : FRep k A} (f : X.Hom Y) {u}
    (h : Piece X u) (hne : f u ≠ 0) :
    InjOn f (Submodule.span k (range fun a => X.ρ a u)) := by
  obtain ⟨R,s,g,r,rfl⟩ := h
  have hi := s.injective (f := f.comp g) (fun e => hne (DFunLike.congr_fun e r))
  have le : Submodule.span k (range fun a => X.ρ a (g r)) ≤ g.toLinearMap.range :=
    Submodule.span_le.mpr <| range_subset_iff.mpr fun a => ⟨_,g.isIntertwining _ _ a r⟩
  intro x hx y hy e
  obtain ⟨_,rfl⟩ := le hx
  obtain ⟨_,rfl⟩ := le hy
  exact congrArg g (hi e)

private theorem Piece.map [IsAlgClosed k] {l : Type} [Field l]
    {X : FRep k A} {Y : FRep l A} {σ : k →+* l} (i : X →ₛₗ[σ] Y)
    (hi : ∀ a x, i (X.ρ a x) = Y.ρ a (i x)) {x} (h : Piece X x) :
    Piece Y (i x) := by
  obtain ⟨R,s,g,r,rfl⟩ := h
  refine ⟨R.map σ,s.map _,(FRep.liftMap i hi).comp (g.map σ),R.toMap σ r,?_⟩
  change FRep.liftMap i hi ((g.map σ) _) = _
  rw [g.map_toMap,FRep.liftMap_toMap]

section

variable [Fintype A]

variable (k A) in
private abbrev regular : FRep k A :=
  .of (W := A → k)
  { toFun a :=
      { toFun v b := v (a⁻¹*b)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    map_one' := by apply LinearMap.ext; intro v; ext; change v (_*_) = _; rw [inv_one,one_mul]; rfl
    map_mul' a b := by apply LinearMap.ext; intro v; ext; change v (_*_) = _; rw [mul_inv_rev,mul_assoc]; rfl }

variable [CharZero k]

private def project (X : FRep k A) (v : X) :
    regular (alg k) A →ₛₗ[(alg k).subtype] X where
  toFun f := ∑ a, (f a).val • X.ρ a v
  map_add' := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum,mul_smul]

private theorem project_intertwine (X : FRep k A) (v : X) (a : A) (f : regular (alg k) A) :
    project X v ((regular (alg k) A).ρ a f) = X.ρ a (project X v f) := by
  change ∑ b, (f (a⁻¹*b)).val • _ = X.ρ a (∑ b, (f b).val • X.ρ b v)
  rw [map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
  rw [map_smul, Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul]
  rfl

end

variable (k A) in
theorem exists_finiteSplit [Finite A] [IsAlgClosed k] [CharZero k] :
    ∃ E : Subfield k, NF E ∧ FiniteSplit E A := by
  classical
  let := Fintype.ofFinite A
  let δ : regular (alg k) A := fun a => if a = 1 then 1 else 0
  obtain ⟨l,sum,hl⟩ := pieces ((regular (alg k) A).semisimple_of_finite) δ
  obtain ⟨E,he,-,mem⟩ := NF.bot.exists_field
    (fun i : {x // x ∈ l} × A => (i.1.val i.2).val)
    (fun i => mem_alg.mp (i.1.val i.2).property)
  refine ⟨E,he,?_⟩
  intro X Y f v hv S hs hz ha hm
  have h : project X v δ = v := by
    change ∑ a, (δ a).val • _ = _
    simp [δ, apply_ite (Subtype.val), ite_smul]
  obtain ⟨x,hx,n⟩ : ∃ x ∈ l, f (project X v x) ≠ 0 := by
    by_contra! ne
    apply hv
    nth_rw 1 [← h,← sum,map_list_sum,map_list_sum,List.map_map]
    exact List.sum_eq_zero (List.forall_mem_map.mpr ne)
  refine ⟨_,?_,n,((hl x hx).map _ (project_intertwine X v)).inj f n⟩
  change ∑ a, (x a).val • X.ρ a v ∈ S
  exact Finset.sum_induction _ _ (fun _ _ hy => ha _ hy _) hz fun a _ =>
    hm _ (mem (⟨x,hx⟩,a)) _ (hs a)

end OAI.NumberTheory.Langlands.GM
