module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Test
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Separating by one good Frobenius per component
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Langlands

open Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}

/-- Identity theorem for power traces of labels. -/
def Rigid (X : FRep (QpBar p) (AbsGal F)) (S : Set (AbsGal F)) : Prop :=
  ∀ (U : Set (AbsGal F)), U ⊆ S → IsOpen U → U.Nonempty →
    ∀ ⦃V W⦄, X.TensorGenerated V → X.TensorGenerated W →
      ∀ n : ℕ, (∀ g ∈ U, V.char (g^n) = W.char (g^n)) →
        ∀ g ∈ S, V.char (g^n) = W.char (g^n)

theorem dense_good [PNT.FrobeniusDensity] (h : X.TraceOK) :
    Dense {g | Good X g} :=
  PNT.FrobeniusDensity.dense_arithmetic (s := {v | X.BigGood v})
    h.eventually_bigGood.degreeOne

private theorem refine_many {A J : Type} [TopologicalSpace A] [Finite J] (S : Set A)
    (P : J → A → Prop) (step : ∀ j U, U ⊆ S → IsOpen U → U.Nonempty →
      ∃ Z ⊆ U, IsOpen Z ∧ Z.Nonempty ∧ ∀ g ∈ Z, P j g)
    (U) (sub : U ⊆ S) (o : IsOpen U) (ne : U.Nonempty) :
    ∃ Z ⊆ U, IsOpen Z ∧ Z.Nonempty ∧ ∀ g ∈ Z, ∀ j, P j g := by
  classical
  let := Fintype.ofFinite J
  suffices ∀ t : Finset J, ∃ Z ⊆ U, IsOpen Z ∧ Z.Nonempty ∧ ∀ g ∈ Z, ∀ j ∈ t, P j g by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction with
  | empty => exact ⟨U, by simp, o, ne, by simp⟩
  | @insert j t _ ih =>
    obtain ⟨Z,s,p,q,r⟩ := ih
    obtain ⟨Y,d,e,f,h⟩ := step j Z (s.trans sub) p q
    refine ⟨Y,d.trans s,e,f, ?_⟩
    simpa only [Finset.forall_mem_insert] using
      fun g hg => And.intro (h g hg) (r g (d hg))

open Subgroup (zpowers mem_zpowers)
variable {Γ : Type} [Group Γ]
variable {π : AbsGal F →* Γ} {δ : Γ} {J : Type}
  {f : J → Gal(AlgClosure ℚ/E)} {y : Fiber π δ} {g : AbsGal y.K}

def slice (y : Fiber π δ) : Set (AbsGal y.K) :=
  {g | π (y.f.galMap g) = δ}

omit [NumberField F] in
theorem QuotOK.slice_open (q : QuotOK X π) (y : Fiber π δ) :
    IsOpen (slice y) := (q.fibers {δ}).preimage y.f.galMap.continuous

omit [NumberField F] in
theorem QuotOK.slice_nonempty (q : QuotOK X π) (y : Fiber π δ) :
    (slice y).Nonempty := by
  obtain ⟨g,hg⟩ := q.surj δ
  have z : g ∈ y.f.range := by
    rw [y.eqn]
    exact show π g ∈ zpowers δ by rw [hg]; exact mem_zpowers _
  obtain ⟨x,rfl⟩ := z
  exact ⟨x,hg⟩

theorem exists_test [PNT.FrobeniusDensity] [TraceTheorem] [Finite J] (h : HY X ι E)
    (f : J → Gal(AlgClosure ℚ/E)) (rig : Rigid (X.galRes y.f) (slice y))
    {U} (sub : U ⊆ slice y) (o : IsOpen U) (ne : U.Nonempty) :
    ∃ g ∈ U, Test X ι f y g := by
  let P := fun (j : J × J) (g : AbsGal y.K) =>
    (∀ n : ℕ, Agree (X.galRes y.f) ι (f j.1) (f j.2) (g^n)) →
    On X ι (f j.1) (f j.2) y
  have h' := h.res y.f
  suffices aux : ∃ Z ⊆ U, IsOpen Z ∧ Z.Nonempty ∧ ∀ g ∈ Z, ∀ j, P j g by
    obtain ⟨Z,s,p,q,r⟩ := aux
    obtain ⟨g,hz,hg⟩ := dense_iff_inter_open.mp (dense_good h'.ok) _ p q
    exact ⟨g,s hz,hg,fun i j => r g hz (i,j)⟩
  refine refine_many _ P ?_ U sub o ne
  intro j N d v w
  by_cases a : On X ι (f j.1) (f j.2) y
  · exact ⟨N, by simp,v,w, fun _ _ _ => a⟩
  unfold On Agree at a
  push Not at a
  obtain ⟨x,hx,n,V,W,Y,b,c,e⟩ := a
  refine ⟨N ∩ {g | W.char (g^n) ≠ Y.char (g^n)}, Set.inter_subset_left,
    v.inter (isOpen_ne_fun
      ((h'.tok.ok b.right).1.continuous_char.comp (continuous_pow n))
      ((h'.tok.ok c.right).1.continuous_char.comp (continuous_pow n))), ?_,
    fun g hg ag => (hg.2 (ag n b c)).elim⟩
  by_contra h0
  refine e (rig N d v w b.right c.right n ?_ x hx)
  intro g hg
  by_contra no
  exact h0 ⟨g,hg,no⟩
