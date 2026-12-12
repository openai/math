module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Resolution.Vertical
import OAI.NumberTheory.Transcendence.Geo.Resolution.Horizontal
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-!
# Read off a model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {U B : Scheme.{0}} {f : B ⟶ Sp k} {g : U ⟶ B} {u : U ⟶ Sp k}
    {ι : Type} {D : ι → U.IdealSheafData}

omit [CharZero k] in
lemma Model.resolves_of [Mono g] (M : Model u) {p : M.Y ⟶ B}
    [IsProjective p] (hp : p ≫ f = M.π) (hj : M.j ≫ p = g)
    (sub : p ⁻¹' Set.range g ⊆ Set.range M.j) :
    M.Resolves g f p where
  projective := inferInstance
  projective_comp _ := by rw [← hp]; infer_instance
  over := hp
  comm := hj
  preimage := sub.antisymm (by
    rintro _ ⟨x,rfl⟩
    rw [Set.mem_preimage, ← Hom.comp_apply, hj]
    exact Set.mem_range_self _)
  isPullback := by
    refine IsPullback.mk' (by rw [hj, Category.id_comp])
      (fun _ _ _ h _ => (cancel_mono M.j).mp h) ?_
    intro Z a b e
    have le : Set.range a ⊆ Set.range M.j := by
      rintro _ ⟨x,rfl⟩
      apply sub
      rw [Set.mem_preimage, ← Hom.comp_apply, e, Hom.comp_apply]
      exact Set.mem_range_self _
    refine ⟨_,IsOpenImmersion.lift_fac _ _ le,?_⟩
    rw [Category.comp_id, ← cancel_mono g, ← e, ← hj,
      ← Category.assoc, IsOpenImmersion.lift_fac]

private lemma output {X : Scene k} {V : Set B}
    [IsQuasiProjective f] [Mono g] [Finite ι] (eq : g ≫ f = u)
    (T : Journey f V g X) {e : ι → ℕ} (h : T.Labels D Set.univ e) :
    ∃ (M : Model u) (p : M.Y ⟶ B), M.Resolves g f p ∧ M.Extends D ∧
      (AmpleUnit V → AmpleUnit (Set.range M.j)) := by
  let J := {i // i < X.n ∧ i ∉ e '' Set.univ}
  have : Finite J :=
    Finite.of_injective (fun i => (⟨i.val,i.property.1⟩ : Fin X.n))
      (fun i j he => Subtype.ext (congrArg Fin.val he))
  let H := X.wall ∘ e
  let A : J → X.X.IdealSheafData := X.wall ∘ Subtype.val
  let w : ι ⊕ J → ℕ := Sum.elim e Subtype.val
  have snc : X.π.SNC (Sum.elim H A) := by
    have inj : Function.Injective w := by
      rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (h.inj trivial trivial he)
      · exact (j.property.2 ⟨i,trivial,he⟩).elim
      · exact (i.property.2 ⟨j,trivial,he.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    rw [show Sum.elim H A = X.wall ∘ w from funext fun i => by cases i <;> rfl]
    exact X.snc inj
  obtain ⟨n,E,_,snc',ir,split⟩ := snc.split_right
  have vs : X.π.SNC E := snc'.restrict Sum.inr_injective
  have range (x) : x ∈ Set.range T.j ↔ ∀ i, x ∉ (E i).support := by
    rw [← split.forall_notMem, ← h.complete]
    simp only [mem_support_iff_stalk_ne_top, not_not]
    refine ⟨fun hx i => hx i i.property.2, fun hx i hi => ?_⟩
    rcases lt_or_ge i X.n with lt|le
    · exact hx ⟨i,lt,hi⟩
    · exact X.past x i le
  have dense : DenseRange T.j := by
    refine (isCartier_prod (s := Finset.univ) (fun i _ => vs.isCartier i)).dense_compl.mono ?_
    exact fun x hx => (range x).mpr fun i hi =>
        hx (mem_support_prod.mpr ⟨i,Finset.mem_univ i,hi⟩)
  let M : Model u := {
    Y := X.X, π := X.π, quasiProjective := T.qp
    j := T.j, over := T.base.trans eq, dense := dense
    n := n, V := E, snc := vs, irreducible := ir, range := range }
  refine ⟨M,T.p,?_,⟨H,fun i => h.label i trivial,snc'⟩,T.ample⟩
  let p : M.Y ⟶ B := T.p
  have : IsProjective p := T.proj
  apply M.resolves_of (p := p) T.over T.comm
  change T.p ⁻¹' Set.range g ⊆ Set.range T.j
  rw [T.interior]
  refine Set.preimage_mono ?_
  rintro _ ⟨x,rfl⟩
  have hx := Set.ext_iff.mp T.interior (T.j x)
  rw [Set.mem_preimage, ← Hom.comp_apply, T.comm] at hx
  exact hx.mp (Set.mem_range_self _)

/-- Flexible form with a chosen smooth ambient and interior chart. -/
theorem embedded {W : Scheme.{0}}
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i]
    (eq : (i ≫ a) ≫ f = u) (snc : u.SNC D) :
    ∃ (M : Model u) (p : M.Y ⟶ B), M.Resolves (i ≫ a) f p ∧ M.Extends D ∧
      (AmpleUnit (Set.range a) → AmpleUnit (Set.range M.j)) := by
  subst u
  have : Smooth (i ≫ a ≫ f) := by rw [← Category.assoc]; exact snc.smooth
  obtain ⟨_,T,_,h⟩ := (vertical f a i).horizontal snc Set.univ
  have := snc.finite
  exact output rfl T h

end OAI.NumberTheory.Transcendence.Resolution
