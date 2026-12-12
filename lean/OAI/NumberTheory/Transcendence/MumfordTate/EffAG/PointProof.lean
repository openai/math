module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsTest

/-! # Effective points

A point over an effective ring is known if it becomes symbolically known
under symbolic base change. This is an especially easy way to calculate.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame

lemma every_eq {R : Type} [CommRing R] (x y : R) :
    Every R (fun _ _ _ ρ => ρ x = ρ y) ↔ x = y := by
  constructor
  · intro h
    rw [← sub_eq_zero]
    apply eq_zero_of_localization
    intro J inst
    rw [map_sub,sub_eq_zero]
    exact h _
  · rintro rfl; intro _ _ _ _; rfl

/-- Recover an element from its symbolic images. -/
lemma recoverScalar :
    Can (ER R, ALL x, (LOCALMODEL R A ρ G, kT G (ρ x)) ⟶ₑ getE x) := by
  eff_intro' R x
  eff_search_eq fun r => Every R (fun _ _ _ ρ => ρ r = ρ x)
  · exact fun r => every_eq r x
  · eff
  · eff

lemma recoverBase :
    Can (RR R, ER S, ALL φ : R →+* S,
      (LOCALMODEL S A σ G, kBase G (σ.comp φ)) ⟶ₑ getE φ) := by
  eff_intro' R S φ r
  eff_aux eff_apply recoverScalar
  eff_intro' A σ G
  eff_change kT G ((σ.comp φ) r); eff

lemma recoverSp :
    Can (RR R, ER S, ALL s : (Sp R).pt S,
      (LOCALMODEL S A σ G, kSp G (s.map σ)) ⟶ₑ getE s.hom) := by
  unfold kSp
  simp only [Sp.toRingHom_map]
  eff_intro' R S s
  eff_change getE s.toRingHom
  eff_apply recoverBase <;> eff

lemma recoverPtData :
    Can (RR R, ER S, ESCH R X,
      ALL x, (LOCALMODEL S A σ G, kNames G X (x.map σ)) ⟶ₑ ptData X x) := by
  eff_intro' R S X x
  eff_symbolic
  unfold point; eff

lemma recoverPoint :
    Can (RR R, ER S, ESCH R X,
      ALL x, (LOCALMODEL S A σ G, kPt G X (x.map σ)) ⟶ₑ pointData X x) := by
  eff_intro' R S X x
  eff_split
  · eff_apply recoverPtData <;> eff
  · eff_aux eff_apply recoverSp
    simp only [← Scheme.pt.pt_map]; eff

lemma recoverFiber :
    Can (RR R, ER S, ESCH R X, ALL (s : (Sp R).pt S) (x : X.pt s),
      (LOCALMODEL S A σ G, kNames G X (x.1.map σ)) ⟶ₑ getE x) := by
  eff_intro' R S X s x
  eff_change ptData X x.1
  eff_apply recoverPtData <;> eff

/-! ## Base-changing points -/

@[scoped effect] lemma symbolOfSp :
    Can (SYMB D A δ G, RR R, RR S, ALL s : (Sp R).pt S,
      getE s.hom ⟶ₑ ALL σ, kBase G σ ⟶ₑ kSp G (s.map σ)) := by
  unfold kSp
  simp only [Sp.toRingHom_map]
  eff

lemma namesOfPoint :
    Can (SL D A δ G, RR R, RR S, SCH R X, ALL x : X.X.pt S,
      ptData X x ⟶ₑ ALL σ, kBase G σ ⟶ₑ kNames G X (x.map σ)) := by
  eff_intro' D A δ G R S X x σ
  eff_apply introNames
  eff_intro a _
  eff_change kP (G.snoc a) (applied (point X x) σ a)
  eff

@[scoped effect] lemma symbolOfPoint :
    Can (SL D A δ G, RR R, RR S, SCH R X, ALL x : X.X.pt S,
      pointData X x ⟶ₑ ALL σ, kBase G σ ⟶ₑ kPt G X (x.map σ)) := by
  eff_intro' D A δ G R S X x σ
  eff_split
  · eff [namesOfPoint]
  · rw [Scheme.pt.pt_map]
    eff

@[scoped effect] lemma namesFiberMap :
    Can (SL D A δ G, ALL (R S : Type) [CommRing R] [CommRing S], SCH R X,
      ALL (s : (Sp R).pt S) (x : X.pt s) (σ : S →+* A),
        kNames G X (x.1.map σ) ⟶ₑ kNames G X (x.map σ).val) := by
  eff_intro' D A δ G R S X s x σ +alg
  eff_apply alg

/-! ## When base itself is local -/

/-- If p is symbolic positive universally, then semidecide it at the base. -/
lemma semiHere :
    Can (ER R, ALL [IsLocalRing R] (p : Sentence R),
      (LOCALMODEL R A ρ G, kP G (p ρ)) ⟶ₑ semi (p (RingHom.id R))) := by
  eff_intro' R p
  eff_have h : epp (fun _ _ _ ρ (_ : Empty → _) => p ρ)
  · eff_symbolic; eff
  eff_obtain e he := h
  eff_semi_via Every R p
  · eff
  · refine ⟨fun h => h _,fun h _ _ _ σ => ?_⟩
    have := ((he _ 0).mpr h).map σ
    rw [RingHom.comp_id] at this
    exact (he _ _).mp this

end OAI.NumberTheory.Transcendence.Effective.Symbolic

namespace OAI.NumberTheory.Transcendence.Effective.PointProof

open Symbolic

lemma hom : GoalOf @PointAPI.hom := by
  eff_intro' R S X x
  eff_aux eff_apply introFull
  eff_intro' A σ G t h
  have : t = Sp.pt σ := (Scheme.pt.pt_id t).symm.trans h
  rw [this,Scheme.pt.pt_hom]; eff

lemma mkPt : GoalOf @PointAPI.mkPt := by
  eff_intro' R S X f
  eff_aux eff_apply recoverPoint
  eff_intro' A σ G
  eff_change kPt G X (Scheme.Hom.pt (X := (base (Sp S)).X) f (Sp.pt σ))
  eff

lemma sp : GoalOf @PointAPI.sp := by
  eff_intro' R S s
  eff_split
  · eff_apply recoverPoint <;> eff
  · eff_apply recoverFiber <;> eff

lemma map : GoalOf @PointAPI.map := by
  eff_intro' R S T X x φ
  eff_aux eff_apply recoverPoint
  simp only [Scheme.pt.map_map]; eff

lemma pt : GoalOf @PointAPI.pt := by
  eff_intro' R S T X Y f x
  eff_aux eff_apply recoverPoint
  simp only [← Scheme.pt.pt_map]; eff

lemma mem : GoalOf @PointAPI.mem := by
  eff_intro' R S X x U
  rw [← Scheme.pt.map_id x]
  eff_apply semiHere S (fun _ _ _ σ => (x.map σ).support ∈ U) <;> eff

lemma names : GoalOf @PointAPI.names := by
  eff_intro' R S X x a
  rw [← Scheme.pt.map_id x]
  eff_apply semiHere S (fun _ _ _ σ => AGFrame.names (σ ∘ a) (x.map σ)) <;> eff

lemma ofName : GoalOf @PointAPI.ofName := by
  eff_intro' R S X s x a h
  eff_aux eff_apply recoverFiber
  eff_intro' A σ G
  eff_apply pointOfName S A σ G R X _ (x.map σ) (σ ∘ a) (AGFrame.names_map h σ) eff_fst <;> eff

lemma eval : GoalOf @PointAPI.eval := by
  eff_intro' R S X x U hx f
  eff_search_eq fun r => x.support ∈ U ∧ r = x.eval f
  · exact fun _ => and_iff_right hx
  · eff
  · eff_intro r
    rw [← Scheme.pt.map_id x]
    eff_apply semiHere S (fun _ _ _ σ =>
      (x.map σ).support ∈ U ∧ σ r = (x.map σ).eval f) <;> eff

@[local effect] lemma points [SchAPI] : GoalOf @PointAPI.points := by
  eff_intro' R S X s
  eff_split
  · eff_enum_rel fun (f : base (Sp S) ⟶ X.baseChange s.hom) (x : X.pt s) =>
      f.hom ≫ (X.cart s.hom).hom = x.1.hom
    · intro f
      exact ⟨⟨⟨_⟩,Scheme.pt.ext (by
        change (f.hom ≫ _) ≫ _ = _
        rw [Category.assoc, Cart.over, f.over_assoc]
        exact Category.id_comp s.hom)⟩,rfl⟩
    · intro x
      exact ⟨_,liftBC_hom (X := base (Sp S)) (Y := X) s.hom x.1.hom
        ((congrArg Scheme.pt.hom x.property).trans (Category.id_comp _).symm)⟩
    · eff
    · eff_intro f x h
      eff_aux eff_apply recoverFiber
      eff_intro' A σ G
      rw [← Scheme.pt.pt_hom, ← h, Scheme.pt.pt_comp]
      eff
  · eff_intro x y
    eff_semi_via Every S (fun _ _ _ σ => x.map σ = y.map σ)
    · eff
    · exact ⟨fun h => Subtype.ext (Scheme.pt.ext_local fun σ =>
        congrArg Subtype.val (h σ)),by rintro rfl; intro _ _ _ _; rfl⟩

@[local effect] lemma cartPt :
    Can (ERING R S T, ESCH R X, ESCH S Y,
      INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Y),
        ALL s : (Sp R).pt T, getE s.hom ⟶ₑ INPUT x : X.pt s, getE (a.pt x)) := by
  eff_intro' R S T X Y u a s x
  eff_aux eff_apply recoverFiber
  simp only [Cart.pt_val,← Scheme.pt.pt_map]; eff

@[local effect] lemma homPt :
    Can (ERING R S, ESCH R X Y, INPUT f : X ⟶ Y,
      ALL s : (Sp R).pt S, getE s.hom ⟶ₑ INPUT x : X.pt s, getE (f.pt x)) := by
  eff_intro' R S X Y f s x
  eff_aux eff_apply recoverFiber
  simp only [pt_val,← Scheme.pt.pt_map]; eff

lemma cartRule [SchAPI] : GoalOf @PointAPI.cart := by
  eff_intro' R S T X Y u a s
  eff_split
  · eff_change getE (fun x : X.pt s => a.pt x); eff
  · eff_intro y
    eff_search_eq fun x : X.pt s => a.pt x = y
    · exact fun _ => ((a.ptEquiv s).eq_symm_apply).symm
    · eff
    · eff

lemma prodRule [SchAPI] : GoalOf @PointAPI.prod := by
  eff_intro' R S X Y s
  eff_split
  · eff_intro z
    eff_change getE ((fst X Y).pt z,(snd X Y).pt z)
    eff
  · eff_intro z
    eff_change getE (pairPt z.1 z.2)
    eff_aux eff_apply recoverFiber
    eff_intro' A σ G
    eff_change kNames G (X.prod Y) ((pairPt z.1 z.2).map σ).1
    rw [map_pairPt]; eff

lemma reflects {R : Type} [CommRing R] {X : SchFT R}
    {K : Type} [Field K] {s : (Sp R).pt K}
    (x y : X.pt s) {A : Type} [CommRing A] [Nontrivial A] (σ : K →+* A)
    (h : x.map σ = y.map σ) : x = y := by
  have : IsSchemeTheoreticallyDominant (Sp.map σ) :=
    dense_specMap (CommRingCat.ofHom σ) σ.injective
  exact Subtype.ext (Scheme.pt.ext (ext_of_dense X.π
    (congrArg Scheme.pt.hom (x.property.trans y.property.symm)) (Sp.map σ)
    (congrArg (Scheme.pt.hom ∘ Subtype.val) h)))

lemma decEqRule [SchAPI] : GoalOf @PointAPI.decEq := by
  eff_intro' R K X s x y
  eff_apply can_decide_semi
  · eff
  · eff_semi_via Every K fun _ _ _ σ => x.map σ ≠ y.map σ
    · eff
    · exact ⟨fun h e => h (RingHom.id K) (by rw [e]),
        fun h _ _ _ σ e => h (reflects x y σ e)⟩

@[local effect] lemma memSetSemi [SubAPI] :
    Can (ERING R, EFIELD K, ESCH R X, ALL x : X.X.pt K, pointData X x ⟶ₑ
      ALL s, setData X s ⟶ₑ semi (x.support ∈ s)) := by
  eff_intro' R K X x s
  eff_semi_via Set.MapsTo x.hom Set.univ s
  · eff_apply SubAPI.mapsTo K R (base (Sp K)) X <;> eff [hom]
  · exact ⟨fun h => h (Set.mem_univ _), fun h y _ => by
      rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
      exact h⟩

@[local effect] lemma memSet [SubAPI] :
    Can (ERING R, EFIELD K, ESCH R X, ALL x : X.X.pt K, pointData X x ⟶ₑ
      ALL s, setData X s ⟶ₑ getE (x.support ∈ s)) := by
  eff_intro' R K X x s
  eff_apply can_decide_semi
  · eff
  · eff_change semi (x.support ∈ sᶜ)
    eff

lemma memField [SubAPI] : GoalOf @PointAPI.memField := by
  eff_intro' R K X x
  eff_split
  · eff
  · eff_intro U
    eff_change getE (x.support ∈ (U : Set X.X))
    eff

theorem assemblyStep [SchAPI] [SubAPI] : PointAPI where
  points := points
  hom := hom
  mkPt := mkPt
  sp := sp
  pt := pt
  map := map
  mem := mem
  eval := eval
  names := names
  ofName := ofName
  decEq := decEqRule
  memField := memField
  prod := prodRule
  cart := cartRule

end OAI.NumberTheory.Transcendence.Effective.PointProof
