module

import OAI.NumberTheory.Transcendence.Eff.Nonuniform
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SubschemeProof
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Constructible
public import OAI.NumberTheory.Transcendence.Geo.Point.ACRange

/-! # Effective constructible sets

We can semidecide inclusion at the symbolic level (alg closed fields).
For complement, we search a description that passes the test.
This works because every constructible set has an algebraic witness:
it is the range of a morphism.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame

open Topology

lemma constructible {R : Type} [CommRing R] [ERep R] {X : SchFT R}
    [AGFrame X] {s} (h : Can (setData X s)) : IsConstructible s :=
  (can_ensureE_iff.mp h).1

@[scoped effect] lemma setEpp :
    Can (RR R, SCH R X, ALL s, setData X s ⟶ₑ eppAC (onSet X s)) := by
  eff_intro' R X s +alg
  eff_change ensureE (IsConstructible s) (eppAC (onSet X s)) at alg
  eff_apply alg eff_body

@[scoped effect] lemma setMemP :
    Can (RR D, ACMODEL D A δ G, RR R, ESCH R X,
      ALL s, setData X s ⟶ₑ ALL x, kPt G X x ⟶ₑ kP G (x.support ∈ s)) := by
  eff_intro' D A δ G R X s x
  eff_kvia ∃ a, names a x ∧ applied (onSet X s) (X.π.pt x).toRingHom a
  · eff
  · simp only [applied,onSet,Sp.pt_toRingHom]
    obtain ⟨a,h⟩ := exists_name x
    exact ⟨fun ⟨_,hx,_,e,hy,g⟩ => AGFrame.unique e hy hx ▸ g,
      fun g => ⟨a,h,x,rfl,h,g⟩⟩


/-- Computing a constructible set. -/
lemma introSet :
    Can (ER R, ESCH R X, ALL (s : Set X.X) (_ : IsConstructible s),
      (ACPT R X A δ G x _h, kP G (x.support ∈ s)) ⟶ₑ setData X s) := by
  eff_intro' R X s hs
  eff_change ensureE (IsConstructible s) (eppAC (onSet X s))
  eff_split
  · eff_aux eff_apply introEppAC
    unfold onSet
    eff
  · exact hs

end OAI.NumberTheory.Transcendence.Effective.Symbolic

namespace OAI.NumberTheory.Transcendence.Effective.SubProof

open Symbolic Topology

lemma acCriterion {R : Type} [CommRing R] (X : SchFT R)
    (p : X.X → Prop) :
    EveryPtAC X (fun _ _ _ x => p x.support) ↔ ∀ x, p x := by
  refine ⟨?_, fun h _ _ _ x => h _⟩
  intro h x
  let A := X.X.Os x
  let K := IsLocalRing.ResidueField A
  simpa only [Scheme.pt.support_map,Scheme.pt.support_ptOs] using
    h (((X.X.ptOs x).map (IsLocalRing.residue A)).map (algebraMap K (AlgebraicClosure K)))

@[scoped effect] lemma subset :
    Can (ER R, ESCH R X, ALL s t, setData X s ⟶ₑ setData X t ⟶ₑ semi (s ⊆ t)) := by
  eff_intro' R X s t
  eff_semi_via EveryPtAC X fun _ _ _ x => x.support ∈ s → x.support ∈ t
  · eff
  · exact acCriterion X (fun x => x ∈ s → x ∈ t)


@[scoped effect] lemma setEq :
    Can (ER R, ESCH R X, ALL s t, setData X s ⟶ₑ setData X t ⟶ₑ semi (s = t)) := by
  eff_intro' R X s t
  rw [Set.Subset.antisymm_iff]; eff

@[scoped effect] lemma univSet :
    Can (ER R, ESCH R X, setData X Set.univ ∧ₑ setData X ∅) := by
  eff_intro' R X
  eff_split
  · eff_aux eff_apply introSet R X _ .univ
    simp; eff
  · eff_aux eff_apply introSet R X _ .empty
    simp; eff

@[scoped effect] lemma operations :
    Can (ER R, ESCH R X, ALL s t, setData X s ⟶ₑ setData X t ⟶ₑ
      (setData X (s ∪ t) ∧ₑ setData X (s ∩ t))) := by
  eff_intro' R X s t +hs +ht
  have a := constructible hs.can
  have b := constructible ht.can
  eff_split
  · eff_aux eff_apply introSet R X _ (a.union b)
    simp; eff
  · eff_aux eff_apply introSet R X _ (a.inter b)
    simp; eff

lemma setFamily : GoalOf @SubAPI.setFamily := by
  eff_intro' R X ι s +alg +hs
  have := SyntaxEff.fin_finite alg.can
  have h (i) : IsConstructible (s i) :=
    constructible (hs.can.input (alg.can.of_finData i))
  eff_split
  · eff_aux eff_apply introSet R X _ (.iUnion h)
    simp; eff
  · eff_aux eff_apply introSet R X _ (.iInter h)
    simp; eff


@[scoped effect] lemma preimage : GoalOf @SubAPI.preimage := by
  eff_intro' R S X Y f t +hf +ht
  eff_aux eff_apply introSet R X _ (f.isConstructible_preimage (constructible ht.can))
  eff_intro' A δ G x _
  eff_kvia (f.pt x).support ∈ t
  · eff
  · rfl

lemma mapsTo : GoalOf @SubAPI.mapsTo := by
  eff_intro' R S X Y f s t
  eff_change semi (s ⊆ f ⁻¹' t)
  eff

/-! ## Ranges -/

@[scoped effect] lemma setRange :
    Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y, setData Y (Set.range f.hom)) := by
  eff_intro' R X Y f
  have h := f.hom.isConstructible_image IsConstructible.univ
  rw [Set.image_univ] at h
  eff_aux eff_apply introSet R Y _ h
  simp only [← Scheme.Hom.ac_mem_range]
  eff

lemma rangeProof : GoalOf @SubAPI.range := by
  eff_intro' R X Y f
  eff_split
  · eff
  · eff_semi_via Set.range f.hom = Set.univ
    · eff
    · rw [Set.range_eq_univ,surjective_iff]

@[scoped effect] lemma setOpen : GoalOf @SubAPI.setOpen := by
  eff_intro' R X U
  rw [← U.range_ι, ← openImm_hom]; eff

@[scoped effect] lemma setSupport : GoalOf @SubAPI.setSupport := by
  eff_intro' R X I
  rw [← I.range_subschemeι, ← closedImm_hom]; eff


variable [SchAPI]

/-- Find a range witness for a promised constructible set, if we can
recognize it. -/
lemma searchRange :
    Can (ERING R, ESCH R X, ALL (s : Set X.X) (_ : IsConstructible s),
      (ESCH R Z, INPUT f : Z ⟶ X, semi (Set.range f.hom = s)) ⟶ₑ
      FIND p : (Σ Z : DSch R, Z.obj ⟶ X), Set.range p.2.hom = s) := by
  eff_intro' R X s hs
  eff_search
  · obtain ⟨Z,f,e⟩ := Constructible.exists_range hs
    obtain ⟨_⟩ := (inferInstance : Nonempty (AGFrame Z))
    exact ⟨⟨display Z,f⟩,e⟩
  · eff
  · eff

lemma image : GoalOf @SubAPI.image := by
  eff_intro' R X Y f s +hs
  eff_aux eff_obtain p hp := searchRange R X s (constructible hs.can)
  rw [← hp, ← Set.range_comp]
  eff_change setData Y (Set.range (p.2 ≫ f).hom)
  eff

@[scoped effect] lemma setCompl : GoalOf @SubAPI.setCompl := by
  eff_intro' R X s +hs
  eff_obtain p hp := searchRange R X sᶜ (constructible hs.can).compl
  · eff
  · eff
  · eff_intro' Z f
    eff_semi_via Set.range f.hom ∪ s = Set.univ ∧ Set.range f.hom ∩ s = ∅
    · eff
    · rw [eq_compl_iff_isCompl, isCompl_iff, disjoint_iff, codisjoint_iff]
      exact and_comm
  rw [← hp]; eff


lemma setBin : GoalOf @SubAPI.setBin := by
  eff_intro' R X s t
  rw [Set.sdiff_eq]
  eff

lemma ofSet : GoalOf @SubAPI.ofSet := by
  eff_intro' R X s h
  eff_search_eq fun U : X.X.Opens => (U : Set X.X) = s
  · intro U; rw [← SetLike.coe_injective.eq_iff]; rfl
  · eff
  · eff

lemma supportCompl : GoalOf @SubAPI.supportCompl := by
  eff_intro' R X I
  eff_apply ofSet R X (I.support : Set X.X)ᶜ I.support.isClosed.isOpen_compl <;> eff

theorem assemblyStep [FullMapAPI] : SubAPI where
  immersion := immersion
  empty := empty
  pullback := pbTest
  opens := opens
  openLE := openLE
  openConst := openConst
  openBin := openBin
  openInf := openInf
  openSub := openSub
  openIncl := openIncl
  openLift := openLift
  openMap := openMap
  openPreimage := openPreimage
  openRange := openRange
  cartOpen := cartOpen
  bcOpen := bcOpen
  ideals := ideals
  idealLE := idealLE
  idealConst := idealConst
  idealSup := idealSup
  idealISup := idealISup
  idealPreimage := idealPreimage
  closedSub := closedSub
  closedIncl := closedIncl
  closedLift := closedLift
  closedMap := closedMap
  leKer := leKer
  ker := kerRule
  supportCompl := supportCompl
  cartClosed := cartClosed
  bcClosed := bcClosed
  setConst := by eff
  setOpen := setOpen
  setSupport := setSupport
  setBin := setBin
  setCompl := setCompl
  setFamily := setFamily
  preimage := preimage
  mapsTo := mapsTo
  image := image
  range := rangeProof
  ofSet := ofSet

end OAI.NumberTheory.Transcendence.Effective.SubProof
