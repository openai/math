module

public import OAI.NumberTheory.Langlands.GM.Forms
public import OAI.NumberTheory.Langlands.GM.Component
public import OAI.NumberTheory.Langlands.GM.NF
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Algebraic points
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open LAG Set

variable {k : Type} [Field k]

theorem exists_specialization [IsAlgClosed k] {A : Type*} [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] :
    Nonempty (A →ₐ[k] k) := by
  obtain ⟨I,h⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  let f : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ k I)⟩

variable {B : Subfield k} {n : Type} [Fintype n] [DecidableEq n]

private theorem specialize [IsAlgClosed B] (x : Gl n k) {p : Gl n k → k}
    (hp : p ∈ formulas n B) (hne : p x ≠ 0) :
    ∃ y : Gl n k, Over B y ∧ p y ≠ 0 ∧ ∀ f ∈ formulas n B, f x = 0 → f y = 0 := by
  let s := insert (p x)⁻¹ (range (Function.uncurry x.val) ∪ range (Function.uncurry x⁻¹.val))
  have hs : s.Finite := ((finite_range _).union (finite_range _)).insert _
  let A := Algebra.adjoin B s
  let m := A.val.toRingHom.mapMatrix (m := n)
  have inj : Function.Injective m := fun a b h =>
    Matrix.ext fun i j => Subtype.ext (congrArg (fun z => z i j) h)
  let X : Matrix n n A := Matrix.of fun i j => ⟨x.val i j,
    Algebra.subset_adjoin (Or.inr (.inl ⟨(i,j),rfl⟩))⟩
  let Y : Matrix n n A := Matrix.of fun i j => ⟨x⁻¹.val i j,
    Algebra.subset_adjoin (Or.inr (.inr ⟨(i,j),rfl⟩))⟩
  let X' : (Matrix n n A)ˣ := ⟨X,Y, inj (by rw [map_mul,map_one]; exact x.mul_inv),
    inj (by rw [map_mul,map_one]; exact x.inv_mul)⟩
  have : Algebra.FiniteType B A :=
    ⟨A.fg_top.mpr (Subalgebra.fg_def.mpr ⟨s,hs,rfl⟩)⟩
  obtain ⟨φ⟩ := exists_specialization (k := ↥B) (A := A)
  let g := (Algebra.ofId B k).comp φ
  let y := Units.map g.toRingHom.mapMatrix.toMonoidHom X'
  have r (f) (hf : f ∈ formulas n B) :
      ∃ a : A, a.val = f x ∧ g a = f y := by
    induction hf using Subring.closure_induction with
    | mem _ h =>
      rcases h with (⟨i,j,rfl⟩|⟨i,j,rfl⟩)|⟨a,ha,rfl⟩
      · exact ⟨X i j,rfl,rfl⟩
      · exact ⟨Y i j,rfl,rfl⟩
      · exact ⟨_,rfl,g.commutes ⟨a,ha⟩⟩
    | zero => exact ⟨0,rfl,map_zero g⟩
    | one => exact ⟨1,rfl,map_one g⟩
    | add _ _ _ _ h h' =>
      obtain ⟨a,ha,ga⟩ := h; obtain ⟨b,hb,gb⟩ := h'
      exact ⟨a+b,by simp [ha,hb,ga,gb]⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨a,ha,ga⟩ := h; obtain ⟨b,hb,gb⟩ := h'
      exact ⟨a*b,by simp [ha,hb,ga,gb]⟩
    | neg _ _ h =>
      obtain ⟨a,ha,ga⟩ := h
      exact ⟨-a,by simp [ha,ga]⟩
  refine ⟨y,fun i j => (φ (X i j)).property,?_,fun f hf hz => ?_⟩
  · obtain ⟨a,ha,ga⟩ := r p hp
    have e : a * (⟨(p x)⁻¹, Algebra.subset_adjoin (Or.inl rfl)⟩ : A) = 1 :=
      Subtype.ext (by simp [ha,hne])
    intro h
    have := congrArg g e
    simp [ga,h] at this
  · obtain ⟨a,ha,ga⟩ := r f hf
    rw [← ga,show a = 0 from Subtype.ext (ha.trans hz),map_zero]

variable [IsAlgClosed k] [CharZero k] {s : Set (Gl n k)}

theorem Invariant.dense [IsAlgClosed B] (h : Invariant B s) (hc : ZClosed k s) :
    s ⊆ zClosure k {x ∈ s | Over B x} := by
  have h' : Invariant B {x ∈ s | Over B x} := by
    intro σ hs x hx; rw [hs.gl hx.2]; exact hx
  intro x hx
  apply (h'.mem_closure x).mpr
  intro p hp hz
  by_contra ne
  obtain ⟨y,hy,ny,hh⟩ := specialize x hp ne
  exact ny (hz y ⟨hc ((h.mem_closure y).mpr fun f hf h => hh f hf (h x hx)),hy⟩)

theorem Invariant.exists_point [IsAlgClosed B] (h : Invariant B s) (hc : ZClosed k s)
    (hs : s.Nonempty) :
    ∃ x ∈ s, Over B x := by
  obtain ⟨x,hx⟩ := hs
  by_contra! hn
  exact one_ne_zero ((h.dense hc hx) (one_mem _) (fun y hy => (hn y hy.1 hy.2).elim)
    : (1 : k) = 0)

variable {G : Subgroup (Gl n k)}

omit [IsAlgClosed k] [CharZero k] in
theorem Stable.component (h : Stable B G) : Stable B (idComp k G) := by
  intro σ hs x hx
  exact subset_idComp (image_subset_iff.mpr (fun _ hy => h σ hs _ (idComp_le hy)))
    (zIrred_idComp.glCongr σ) ⟨_,one_mem _,map_one _⟩ ⟨_,hx,rfl⟩

def Representatives (B : Subfield k) (G : Subgroup (Gl n k)) : Prop :=
  ∀ x ∈ G, ∃ y, Over B y ∧ x⁻¹ * y ∈ idComp k G

theorem Stable.representatives (h : Stable B G) (hf : NF B)
    (hc : ZClosed k (G : Set (Gl n k))) :
    ∃ E, NF E ∧ B ≤ E ∧ Representatives E G := by
  have hd := (h.mono hf.le_alg).invariant.dense hc
  obtain ⟨s,hs,fin,cover⟩ := finite_translates (H := idComp k G) idComp_finiteIndex
  have := fin.to_subtype
  have hr (x : s) := component_rep hc (fun _ hx => hx.1) hd (hs x.property)
  choose y hy he using hr
  obtain ⟨E,hf,le,mem⟩ := hf.exists_field
    (fun i : s × n × n => (y i.1).val i.2.1 i.2.2)
    (fun i => mem_alg.mp ((hy i.1).2 ..))
  refine ⟨E,hf,le,fun x hx => ?_⟩
  obtain ⟨z,hz,hzx⟩ := cover x hx
  let a : s := ⟨z,hz⟩
  refine ⟨y a,fun i j => mem (a,i,j),?_⟩
  change a.val⁻¹ * x ∈ _ at hzx
  simpa [mul_assoc] using mul_mem (inv_mem hzx) (he a)

omit [IsAlgClosed k] [CharZero k] in
theorem Stable.between (h : Stable B G) (hr : Representatives B G)
    {J : Subgroup (Gl n k)} (hj : J ≤ G) (hle : idComp k G ≤ J) :
    Stable B J := by
  intro σ hs x hx
  obtain ⟨y,hy,e⟩ := hr x (hj hx)
  have a := hle (h.component σ hs _ e)
  rw [map_mul,map_inv,hs.gl hy] at a
  simpa [mul_assoc] using J.mul_mem (J.mul_mem hx (hle e)) (J.inv_mem a)

theorem Invariant.equations (h : Invariant B s) (hc : ZClosed k s) :
    ∃ P : Set (Gl n k → k), P.Finite ∧ (∀ f ∈ P, f ∈ formulas n B) ∧
      ∀ x, x ∈ s ↔ ∀ f ∈ P, f x = 0 := by
  let A (t : Set (Gl n k)) : Prop :=
      ∃ P : Set (Gl n k → k), P.Finite ∧ (∀ f ∈ P, f ∈ formulas n B) ∧
        ∀ x ∈ t, x ∈ s ↔ ∀ f ∈ P, f x = 0
  suffices aux : ∀ t, ZClosed k t → A t by
    simpa [A] using aux _ zClosed_univ
  refine fun a ha => zClosed_induction k (P := A) ?_ ha
  intro t ht ih
  by_cases le : t ⊆ s
  · exact ⟨∅,finite_empty,by simp,fun x hx => by simp [le hx]⟩
  obtain ⟨x,hx,nx⟩ := not_subset.mp le
  have n : x ∉ zClosure k s := fun hx => nx (hc hx)
  rw [h.mem_closure] at n
  push Not at n
  obtain ⟨p,hp,hz,ne⟩ := n
  have u : ZClosed k {x | p x = 0} := zClosed_singleton.preimage (regular_formulas hp)
  obtain ⟨P,fin,mem,eq⟩ := ih _ (ht.inter u)
    ⟨inter_subset_left,fun le => ne (le hx).2⟩
  refine ⟨insert p P,fin.insert _,forall_mem_insert.mpr ⟨hp,mem⟩,fun y hy => ?_⟩
  rw [forall_mem_insert]
  exact ⟨fun h => ⟨hz y h,(eq y ⟨hy,hz y h⟩).mp h⟩,
    fun h => (eq y ⟨hy,h.1⟩).mpr h.2⟩

end OAI.NumberTheory.Langlands.GM
