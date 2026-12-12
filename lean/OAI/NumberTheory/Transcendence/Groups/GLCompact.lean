module

public import OAI.NumberTheory.Transcendence.Groups.GLDiagram
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Shared.TupleDiagram

/-! # Compactness of matrix tensor diagrams

The finite dimensional projection of a subgroup prescribed by arbitrarily
many constraints on matrix tuples already coincides with the projection
of one prescribed by finitely many constraints.

The basic reason is the closed image theorem for algebraic groups;
we have DCC along finite projections. No countability is required.
-/

namespace OAI.NumberTheory.Transcendence.Groups
open Matrix Set

noncomputable section

variable {K : Type*} [CommRing K]

section Finite

variable {V : Type} {d : V → Type}
  [∀ v, DecidableEq (d v)] [∀ v, Fintype (d v)]

public theorem GLRel.zClosed_holds (r : GLRel d K) (σ : K →+* ℂ) :
    ZClosed {g | r.Holds σ g} := by
  cases r with
  | fix => apply Regular.zClosed_eq <;> fun_prop
  | arr => apply Regular.zClosed_eq <;> fun_prop
  | pair =>
    apply Regular.zClosed_eq
    · fun_prop
    · apply Regular.matrix_mul regular_const
      apply Regular.matrix_kronecker <;> fun_prop

variable (D : GLDiagram d K) (σ : K →+* ℂ)

public theorem GLDiagram.zClosed_holds : ZClosed {g | D.Holds σ g} := by
  simp_rw [D.holds_iff]
  exact zClosed_setOf_forall fun r ↦ zClosed_setOf_forall fun _ ↦ r.zClosed_holds σ

variable [Finite V]

/-- In finite dimensions, finitely many constraints suffice. -/
public theorem GLDiagram.finite_rels :
    ∃ l : List (GLRel d K), (∀ r ∈ l, D.required r) ∧
      ∀ g, (D.Holds σ g ↔ ∀ r ∈ l, r.Holds σ g) := by
  obtain ⟨t, ht⟩ := exists_finite_iInter_zClosed
    (fun r : { r // D.required r } ↦ r.1.zClosed_holds σ)
  let l := t.toList.map Subtype.val
  have hl r (hr : r ∈ l) : D.required r := by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hr
    exact r.prop
  refine ⟨l, hl, fun g ↦ ⟨fun hg r hr ↦ hg.rel (hl r hr), ?_⟩⟩
  intro hg
  apply D.holds_iff.mpr
  intro r hr
  have : g ∈ ⋂ i : { r // D.required r }, {g | i.1.Holds σ g} := by
    rw [← ht]
    exact mem_iInter₂.mpr fun i hi ↦ hg _ (List.mem_map.mpr ⟨i, by simpa, rfl⟩)
  exact mem_iInter.mp this ⟨r, hr⟩

end Finite

open TopologicalSpace in
lemma z_dcc {X : Type} [Preaffine X] [Affine X]
    {s : Set (Set X)} (h : ∀ t ∈ s, ZClosed t) : s.WellFoundedOn (· < ·) := by
  let := zariski X
  exact InvImage.wf (fun t : s ↦ (⟨t.1, h t.1 t.2⟩ : Closeds X)) wellFounded_lt

namespace GLDiagram

variable {V : Type*} {d : V → Type} [∀ v, DecidableEq (d v)] [∀ v, Fintype (d v)]
  (D : GLDiagram d K) (σ : K →+* ℂ)

def tuples : TupleDiagram (fun v ↦ GL (d v) ℂ) where
  allow v := (D.reindex v).group σ
  reindex h f := Holds.reindex h f
  diagonal {i} {x} hx := by
    have hx' := ((D.reindex (fun _ : Bool ↦ i)).mem_group.mp hx).arr
      (v := true) (w := false) (D.identity i)
    exact Units.ext (by simpa using hx')

lemma tuples_solutions : (D.tuples σ).solutions = D.group σ := by
  ext g
  constructor
  · intro h
    constructor
    · intro v hv
      exact (mem_group.mp (h (fun _ : Unit ↦ v))).fixed (v := ()) hv
    · intro v w f hf
      exact (mem_group.mp (h (fun b ↦ cond b v w))).arr (v := true) (w := false) hf
    · intro v w u f hf
      exact (mem_group.mp (h (fun i : Fin 3 ↦ if i = 0 then v else if i = 1 then w else u))).pair
        (v := 0) (w := 1) (u := 2) hf
  · exact fun h _ _ v ↦ Holds.reindex h v

variable {α β : Type} [Finite α] [Finite β]

lemma projection_zClosed (v : α → V) (w : β → V) :
    ZClosed ((D.tuples σ).projection v w) := by
  let G := (D.reindex (Sum.elim v w)).group σ
  let f : (∀ i, GL (d (Sum.elim v w i)) ℂ) →* (∀ i, GL (d (v i)) ℂ) :=
    MonoidHom.pi fun i ↦ Pi.evalMonoidHom _ (Sum.inl i)
  have hG : ZClosed (G : Set (∀ i, GL (d (Sum.elim v w i)) ℂ)) :=
    (D.reindex (Sum.elim v w)).zClosed_holds σ
  have hf : Regular f := regular_pi fun i ↦ regular_apply (Sum.inl i)
  exact hG.map hf

lemma dcc : (D.tuples σ).DCC where
  projection v := by
    apply z_dcc
    rintro _ ⟨β, _, w, rfl⟩
    exact projection_zClosed ..
  fiber i := by
    apply z_dcc
    rintro _ ⟨α, β, _, _, v, x, w, rfl⟩
    unfold TupleDiagram.fiber
    apply (projection_zClosed ..).preimage
    apply regular_pi
    rintro (_ | _)
    · exact regular_id
    · exact regular_const

/-- The exact image is determined after adjoining finitely many more
vertices and imposing constraints on that larger tuple. -/
public theorem finite_image (v : α → V) :
    ∃ n, ∃ w : Fin n → V,
      (D.image σ v : Set (∀ i, GL (d (v i)) ℂ)) =
        (fun g i ↦ g (Sum.inl i)) '' {g | (D.reindex (Sum.elim v w)).Holds σ g} := by
  obtain ⟨n, w, h⟩ := (D.tuples σ).finite_projection (D.dcc σ) v
  rw [tuples_solutions] at h
  exact ⟨n, w, h⟩

public theorem zClosed_image (v : α → V) :
    ZClosed (D.image σ v : Set (∀ i, GL (d (v i)) ℂ)) := by
  obtain ⟨n, w, h⟩ := D.finite_image σ v
  rw [h]
  exact D.projection_zClosed σ v w

/-- Satisfaction of arbitrary predicates by solutions projected to finitely
many coordinates has finite witnesses. -/
public theorem forall_image_iff (v : α → V) (P : (∀ i, GL (d (v i)) ℂ) → Prop) :
    (∀ x ∈ D.image σ v, P x) ↔
      ∃ n, ∃ w : Fin n → V, ∃ l : List (GLRel (fun i ↦ d (Sum.elim v w i)) K),
        (∀ r ∈ l, (D.reindex (Sum.elim v w)).required r) ∧
        ∀ g, (∀ r ∈ l, r.Holds σ g) → P (fun i ↦ g (Sum.inl i)) := by
  constructor
  · intro h
    obtain ⟨n, w, hw⟩ := D.finite_image σ v
    obtain ⟨l, hl, hgl⟩ := (D.reindex (Sum.elim v w)).finite_rels σ
    exact ⟨n, w, l, hl, fun g hg ↦ h _ (Set.ext_iff.mp hw _ |>.mpr ⟨g, (hgl g).mpr hg, rfl⟩)⟩
  · rintro ⟨n, w, l, hl, h⟩ x hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    exact h _ (fun r hr ↦ (hg.reindex _).rel (hl r hr))

omit [Finite α] in
public theorem definedOver_image {L : Type} [Field L] [Algebra L ℂ] (D : GLDiagram d L)
    (v : α → V) :
    DefinedOver L (D.image (algebraMap L ℂ) v : Set (∀ i, GL (d (v i)) ℂ)) := by
  intro τ hτ x hx
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
  have h := hg.map τ.toRingHom
  rw [show τ.toRingHom.comp (algebraMap L ℂ) = algebraMap L ℂ from RingHom.ext hτ] at h
  exact h.mem_image v


/-- Finitely many "fixed" requirements suffice. -/
public theorem finite_fixed (v : V) (s : Set V)
    (h : ∀ g, D.Holds σ g → (∀ i ∈ s, g i = 1) → g v = 1) :
    ∃ t : Set V, t.Finite ∧ t ⊆ s ∧
      (∀ g, D.Holds σ g → (∀ i ∈ t, g i = 1) → g v = 1) := by
  let D' : GLDiagram d K := { D with fixed i := D.fixed i ∨ i ∈ s }
  obtain ⟨n, w, e⟩ := D'.finite_image σ (fun _ : Unit ↦ v)
  let u := Sum.elim (fun _ : Unit ↦ v) w
  refine ⟨range u ∩ s, (finite_range _).inter_of_left _, inter_subset_right, fun g hg ht ↦ ?_⟩
  have : (D'.reindex u).Holds σ (fun i ↦ g (u i)) := by
    refine ⟨?_, fun ha ↦ hg.arr ha, fun hp ↦ hg.pair hp⟩
    rintro i (hi | hi)
    · exact hg.fixed hi
    · exact ht (u i) ⟨mem_range_self _, hi⟩
  obtain ⟨f, hf, ef⟩ := mem_image.mp ((Set.ext_iff.mp e (fun _ ↦ g v)).mpr ⟨_, this, rfl⟩)
  exact (congrFun ef ()).symm.trans (h f
    ⟨fun hi ↦ hf.fixed (Or.inl hi), fun ha ↦ hf.arr ha, fun hp ↦ hf.pair hp⟩
    (fun i hi ↦ hf.fixed (Or.inr hi)))

end GLDiagram
end
end OAI.NumberTheory.Transcendence.Groups
