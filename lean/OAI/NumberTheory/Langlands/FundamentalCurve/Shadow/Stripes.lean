module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Rack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Backdrop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Closed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack

/-!
# Rack of tests over a row stage
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

namespace Place

variable {I T : Type} {c : I → T}

lemma saturate {S : Set I} (p : Place c c) (hp : Set.range p ⊆ S) :
    ∃ q : Place c c, Set.range q = S := by
  let f : I → S := fun i => ⟨p i, hp ⟨_,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ e => p.injective (congrArg Subtype.val e)
  obtain ⟨q,hi,he⟩ := Function.Embedding.schroeder_bernstein_of_rel hf
    Subtype.val_injective (fun i (j : S) => c j = c i) p.label (fun _ => rfl)
  refine ⟨⟨⟨_,Subtype.val_injective.comp hi.1⟩, he⟩, Set.Subset.antisymm
    (Set.range_subset_iff.mpr (fun i => (q i).prop)) (fun i h => ?_)⟩
  obtain ⟨j,hj⟩ := hi.2 ⟨i,h⟩
  exact ⟨j,congrArg Subtype.val hj⟩

theorem factor_of_range {p q : Place c c} (h : Set.range p ⊆ Set.range q) :
    ∃ r, q * r = p := by
  choose r hr using Set.range_subset_iff.mp h
  have hr' : Function.Injective r := fun i j e => p.injective (by rw [← hr,← hr,e])
  have hc i : c (r i) = c i := by rw [← q.label (r i),hr,p.label]
  exact ⟨⟨⟨_,hr'⟩,hc⟩, ext hr⟩

end Place

namespace Stage

open CategoryTheory Sites HeckeLFunctions.Lift.Setup

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {m : M → Model k P}

variable (B : Stage m)

/-- Independent placements in a state. -/
structure Stripes where
  A : B.State
  place : Sect → B.Rows
  mono : Monotone (fun S => Set.range (place S))
  total : place Sect.total = 1
  disjoint {S T} : Disjoint S.val T.val → Disjoint (Set.range (place S)) (Set.range (place T))
  closed S : FppfClosed (A.part (Set.range (place S)))

variable {B}

lemma stripes (h : B.CanCloseColumns) : Nonempty B.Stripes := by
  obtain ⟨_,A,p,_,hd,_,hc⟩ := h ⊥
  have num (i) : ∃ n, ∀ j, i ∈ Set.range (p j) → n = j := by
    by_cases h : ∃ j, i ∈ Set.range (p j)
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ hg => by_contra fun ne => Set.disjoint_left.mp (hd ne) hj hg⟩
    · exact ⟨0,fun j hg => (h ⟨j,hg⟩).elim⟩
  choose f hf using num
  have sub {S : Sect} {j} (hj : j ∈ S.val) : Set.range (p j) ⊆ f ⁻¹' S.val :=
    fun i hi => show f i ∈ _ by rwa [hf i j hi]
  have get (S : Sect) : ∃ q : B.Rows, Set.range q = f ⁻¹' S.val ∧ (S = Sect.total → q = 1) := by
    by_cases h : S = Sect.total
    · subst S; exact ⟨1,Set.range_id,fun _ => rfl⟩

    obtain ⟨j,hj⟩ := S.2
    obtain ⟨q,hq⟩ := Place.saturate _ (sub hj)
    exact ⟨q,hq,fun e => (h e).elim⟩
  choose q hq he using get
  refine ⟨⟨A,q,?_,he _ rfl,?_,?_⟩⟩
  · intro S T h; beta_reduce; rw [hq,hq]; exact Set.preimage_mono h
  · intro S T h; rw [hq,hq]; exact h.preimage _
  · intro S; obtain ⟨j,hj⟩ := S.2; exact hc _ j (by rw [hq]; exact sub hj)

namespace Stripes

variable (s : B.Stripes) {S T U : Sect}

/-- Factorization between placements. -/
def step (h : S ≤ T) : B.Rows :=
  (Place.factor_of_range (s.mono h)).choose

lemma factor (h : S ≤ T) : s.place T * s.step h = s.place S :=
  (Place.factor_of_range (s.mono h)).choose_spec

lemma step_eq (h : S ≤ T) {p} (hp : s.place T * p = s.place S) : s.step h = p :=
  Place.ext fun i => (s.place T).injective (DFunLike.congr_fun ((s.factor h).trans hp.symm) i)

abbrev part (S) := s.A.part (Set.range (s.place S))

lemma part_mono : Monotone s.part :=
  fun _ _ h _ hx => B.envOn_mono (s.mono h) hx

def pt (S) : B.Chart →ₐ[k] s.part S :=
  (s.A.incl.comp (B.rowMap (s.place S))).codRestrict _ fun x =>
    let ⟨_,hx⟩ := x.cover
    ⟨_, fun _ hi => let ⟨_,_,e⟩ := Finset.mem_map.mp hi; ⟨_,e⟩,
      ((B.mem_word _ _).mp (B.rowMap_mem hx (s.place S))).safe⟩

abbrev box (S : Sect) : B.stack.Test :=
  Record.Chart.test (CommAlgCat.ofHom (s.pt S)).op

def go (h : S ≤ T) : s.box T ⟶ s.box S :=
  Record.Chart.gen (CommAlgCat.ofHom (Subalgebra.inclusion (s.part_mono h))).op
    (s.step h) (by
      apply Quiver.Hom.unop_inj
      ext x : 2
      apply Subtype.ext
      change s.A.incl (B.rowMap (s.place T) (B.rowMap (s.step h) x)) =
        s.A.incl (B.rowMap (s.place S) x)
      rw [← B.rowMap_mul, s.factor])

lemma go_id (S) : s.go (le_refl S) = 𝟙 _ := by
  have e := s.step_eq (le_refl S) (mul_one _)
  unfold go
  simp only [e]
  exact Record.Chart.gen_id ..

lemma go_comp (h : S ≤ T) (h' : T ≤ U) :
    s.go h' ≫ s.go h = s.go (h.trans h') := by
  have e : s.step (h.trans h') = s.step h' * s.step h :=
    s.step_eq _ (by rw [← mul_assoc,s.factor,s.factor])
  unfold go
  rw [Record.Chart.gen_comp]; simp only [e]
  rfl

abbrev rack : Rack B.stack where
  box := s.box
  go := s.go
  id := s.go_id
  comp := s.go_comp
  closed := s.closed

/-- Interpretation. -/
def bg (S) : (s.box S).base.unop →ₐ[k] B.backdrop :=
  s.A.toBackdrop.comp (s.part S).val

lemma bg_injective (S) : Function.Injective (s.bg S) :=
  fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : B.backdrop => z.val) e))

lemma bg_origin (S) (x) :
    s.bg S (coeff (baseMap (Record.Chart.toChart (s.box S))) x) =
    B.toBackdrop (B.rowMap (s.place S) x) := by
  rw [Record.Chart.base_toChart]; rfl

lemma bg_go (h : S ≤ T) (x) : s.bg T (coeff (baseMap (s.go h)) x) = s.bg S x := by
  rw [go, Record.Chart.base_gen]; rfl

end Stripes

variable (B)

/-- A rack with a backdrop reading preserving disjointness of columns. -/
structure Mill {D : Display k} (y : D.Obj B.origin.base) where
  rack : Rack D
  bg : rack.whole.base.unop →ₐ[k] B.backdrop
  load : rack.whole ⟶ ⟨_,y⟩
  eq (x) : bg (coeff (baseMap load) x) = B.toBackdrop x
  sparse {S T : Sect} : Disjoint S.val T.val → ∀ x y,
    ∃ I J : Finset P.I, Disjoint I J ∧
      (bg (coeff (baseMap (rack.proj S)) x)).val ∈ B.bg I ∧
      (bg (coeff (baseMap (rack.proj T)) y)).val ∈ B.bg J

variable {B}

/-- Mill on the stack. -/
abbrev Stripes.mill (s : B.Stripes) : B.Mill (D := B.stack) B.origin.data where
  rack := s.rack
  bg := s.bg _
  load := Record.Chart.toChart _
  eq x := by rw [s.bg_origin, s.total, B.rowMap_one]

  sparse {S T} h x y := by
    change ∃ I J, Disjoint I J ∧ (s.bg _ (coeff (baseMap (s.go _)) x)).val ∈ B.bg I ∧
      (s.bg _ (coeff (baseMap (s.go _)) y)).val ∈ B.bg J
    rw [s.bg_go,s.bg_go]
    obtain ⟨I,hI,hx⟩ := x.prop
    obtain ⟨J,hJ,hy⟩ := y.prop
    exact ⟨I,J,Finset.disjoint_coe.mp ((s.disjoint h).mono hI hJ),hx.bg,hy.bg⟩

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
