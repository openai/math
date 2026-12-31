module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Change

/-!
# Gluing disjoint framed plaques
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap

open Set

open MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  (s : S.FanMap) (l : S.Scope p)
  {I : Type*} (v : I → S.FanMap)

lemma front_glue [Finite I]
    (h : Pairwise (fun i j => Disjoint (v i).land (v j).land)) :
    ∃ s : S.FanMap, s.front = ⋃ i, (v i).front := by
  let := Fintype.ofFinite I
  let A := Σ i, Fin (v i).n
  let e := (Fintype.equivFin A).symm
  let foot (a : A) := Offset.tube ((v a.1).base a.2) ''
    (((v a.1).mask a.2 : Set _) ×ˢ S.b)
  have sub (i) (a) : foot ⟨i,a⟩ ⊆ (v i).land := subset_iUnion (fun b => foot ⟨i,b⟩) a
  have apart : Pairwise (fun a b => Disjoint (foot a) (foot b)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ n
    by_cases eq : i = j
    · subst j
      exact (v i).apart (by rintro rfl; exact n rfl)
    · exact (h eq).mono (sub i a) (sub j b)
  refine ⟨⟨_,fun k => (v (e k).1).base (e k).2,
    fun k => (v (e k).1).mask (e k).2,fun k => (v _).reads _,
    fun _ _ n => apart (e.injective.ne n)⟩, ?_⟩
  unfold front
  rw [iUnion_sigma']
  exact e.surjective.iUnion_comp (fun a =>
    (fun g : Offset S.n F => (Offset.adel g)⁻¹ • (v a.1).base a.2) '' (v a.1).mask a.2)

lemma front_iUnion_iff :
    s.front = ⋃ i, (v i).front ↔
      (∀ i, (v i).Sub s) ∧ s.land = ⋃ i, (v i).land := by
  constructor
  · intro eq
    refine ⟨fun i => ?_, ?_⟩
    · rw [Sub,eq]
      exact subset_iUnion (fun i => (v i).front) i
    · ext x
      simp only [mem_land,eq,mem_iUnion]
      constructor
      · rintro ⟨y,⟨i,h⟩,p⟩
        exact ⟨i,y,h,p⟩
      · rintro ⟨i,y,h,p⟩
        exact ⟨y,⟨i,h⟩,p⟩
  · rintro ⟨sub,eq⟩
    refine Subset.antisymm ?_ (iUnion_subset sub)
    intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp (eq.subset (s.front_subset hx))
    exact mem_iUnion.mpr ⟨i,(sub i).front_eq.symm.subset ⟨hx,h⟩⟩

lemma glue [Finite I] (h : Pairwise (fun i j => Disjoint (v i).land (v j).land)) :
    ∃ s : S.FanMap, (∀ i, (v i).Sub s) ∧ s.land = ⋃ i, (v i).land := by
  obtain ⟨s,t⟩ := front_glue v h
  exact ⟨s,(s.front_iUnion_iff v).mp t⟩

variable [HaveLocale]

lemma coin_iUnion_iff [Finite I] :
    s.coin l = ⋃ i, (v i).coin l ↔ s.land = ⋃ i, (v i).land := by
  let := (l.setting Unit).action
  rw [eq_comm, s.eq_coin_iff l (isClopen_iUnion_of_finite (fun i => (v i).clopen_coin l))]
  constructor
  · intro h
    ext x
    rw [mem_iUnion]
    exact (h (fun _ => x)).symm.trans
      (mem_iUnion.trans (exists_congr fun i => (v i).represents_coin l (fun _ => x)))
  · intro h d
    rw [h,mem_iUnion,mem_iUnion]
    exact exists_congr fun i => (v i).represents_coin l d

lemma sub_of_coin_iUnion [Finite I]
    (sub : ∀ i, (v i).Sub s) (eq : s.coin l = ⋃ i, (v i).coin l)
    {t : S.FanMap} (h : ∀ i, (v i).Sub t) : s.Sub t := by
  rw [Sub, (s.front_iUnion_iff v).mpr ⟨sub,(s.coin_iUnion_iff l v).mp eq⟩]
  exact iUnion_subset h

include l in
lemma mass_iUnion [Fintype I] (eq : s.land = ⋃ i, (v i).land)
    (h : Pairwise (fun i j => Disjoint (v i).land (v j).land)) :
    s.mass = ∑ i, (v i).mass := by
  classical
  suffices ∀ (U : Finset I) (a : S.FanMap), a.land = ⋃ i ∈ U, (v i).land →
      a.mass = ∑ i ∈ U, (v i).mass from
    this _ _ (by simpa using eq)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro a e
    simp [mass,e]
  | @insert i U hi ih =>
    intro a e
    obtain ⟨b,-,eb⟩ := glue (fun i : U => v i)
      (fun _ _ hij => h (Subtype.val_injective.ne hij))
    have e' : b.land = ⋃ i ∈ U, (v i).land := eb.trans (iUnion_subtype _ _)
    rw [Finset.set_biUnion_insert,← e'] at e
    rw [a.mass_union l e, ih b e', Finset.sum_insert hi]
    rw [eb]
    refine disjoint_iUnion_right.mpr fun j => h ?_
    exact fun hij => hi (hij.symm ▸ j.property)

lemma glue_coin [Fintype I]
    (h : Pairwise (fun i j => Disjoint ((v i).coin l) ((v j).coin l))) :
    ∃ s : S.FanMap, (∀ i, (v i).Sub s) ∧ s.coin l = ⋃ i, (v i).coin l ∧
      s.mass = ∑ i, (v i).mass := by
  have d := fun i j ne => ((v i).coin_disjoint_iff l (v j)).mp (h ne)
  obtain ⟨s,a,e⟩ := glue v d
  exact ⟨s,a,(s.coin_iUnion_iff l v).mpr e,s.mass_iUnion l v e d⟩

lemma glue_coin_pair (a b : S.FanMap) (h : Disjoint (a.coin l) (b.coin l)) :
    ∃ s : S.FanMap, a.Sub s ∧ b.Sub s ∧ s.coin l = a.coin l ∪ b.coin l ∧
      s.mass = a.mass + b.mass := by
  obtain ⟨s,p,e,-⟩ := glue_coin l (fun i : Bool => if i then b else a)
    (by
      rintro (_|_) (_|_) n
      · exact (n rfl).elim
      · exact h
      · exact h.symm
      · exact (n rfl).elim)
  have u : s.coin l = a.coin l ∪ b.coin l := by
    ext x
    rw [e,mem_iUnion,mem_union]
    simp
  exact ⟨s,p false,p true,u,s.mass_union l ((s.coin_union_iff l a b).mp u)
    ((a.coin_disjoint_iff l b).mp h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap
