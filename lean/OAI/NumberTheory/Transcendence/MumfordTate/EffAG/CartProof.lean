module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.HomProof

/-! # Effective products and base change

Continuation of the scheme API. These are straightforward with fibers.
For enumeration of cartesian maps we use Iso enumeration.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame


/-! ## Pairs -/

@[scoped effect high] lemma prodArity :
    Can (RR R, ESCH R X Y, getE (arity (X.prod Y))) := by
  eff_intro' R X Y
  eff_change getE (arity X + arity Y)
  eff

@[scoped effect] lemma pairPtNames :
    Can (SL D A δ G, RR R, ESCH R X Y, ALL (s : (Sp R).pt A) (x : X.pt s) (y : Y.pt s),
      kNames G X x.1 ⟶ₑ kNames G Y y.1 ⟶ₑ kNames G (X.prod Y) (pairPt x y).1) := by
  eff_intro' D A δ G R X Y s x y
  eff_apply introNames
  simp only [prod_names, ← pt_val, fst_pairPt, snd_pairPt]
  eff

/-! ## Cartesian action -/

@[scoped effect] lemma cartFiberNames :
    Can (SL D A δ G, RR R, RR S, ESCH R X, SCH S Y,
      ALL u, INPUT a : Cart u X Y, ALL (s : (Sp R).pt A) (x : X.pt s),
        kPt G X x.1 ⟶ₑ kNames G Y (a.pt x).1) := by
  simp only [Cart.pt_val]
  eff


lemma introCart :
    Can (ER R, RR S, ESCH R X, SCH S Y, getE (arity Y) ⟶ₑ
      ALL u, ALL a : Cart u X Y,
        (LOCALMODEL R A ρ G, ALL x : X.pt (Sp.pt ρ),
          kPt G X x.1 ⟶ₑ kNames G Y (a.pt x).1) ⟶ₑ
        getE a) := by
  eff_intro' R S X Y u a +alg
  eff_rep
  eff_apply introMapData
  · eff
  · eff
  · eff
  · eff_intro' A ρ G x h
    eff_apply alg A ρ G ⟨x,h⟩
    eff_change kPt G X x; eff

end OAI.NumberTheory.Transcendence.Effective.Symbolic

namespace OAI.NumberTheory.Transcendence.Effective.SchProof

open AGFrame Symbolic

/-! ## Products -/

@[scoped effect] lemma prodData :
    Can (ER R, ESCH R X Y, schemeData (X.prod Y)) := by
  eff_intro' R X Y
  eff_apply introScheme
  · eff
  · eff
  eff_intro' A ρ G a b
  eff_kvia ∃ (x : X.pt (Sp.pt ρ)) (y : Y.pt (Sp.pt ρ)),
    names a (pairPt x y).1 ∧ names b (pairPt x y).1
  · eff
  · constructor
    · rintro ⟨_,_,h⟩; exact ⟨_,h⟩
    · rintro ⟨z,h⟩
      exact ⟨(fst _ _).pt z,(snd _ _).pt z, by rw [pairPt_fst_snd]; exact h⟩


@[scoped effect] lemma proj :
    Can (ER R, ESCH R X Y, getE (fst X Y) ∧ₑ getE (snd X Y)) := by
  eff_intro' R X Y
  eff_split
  · eff_apply introHomGraph
    · eff
    · eff
    · eff
    eff_intro' A ρ G z x
    eff_kvia ∃ y, pairPt x y = z
    · eff
    · exact ⟨by rintro ⟨_,rfl⟩; exact fst_pairPt .., by rintro rfl; exact ⟨_,pairPt_fst_snd _⟩⟩
  · eff_apply introHomGraph
    · eff
    · eff
    · eff
    eff_intro' A ρ G z y
    eff_kvia ∃ x, pairPt x y = z
    · eff
    · exact ⟨by rintro ⟨_,rfl⟩; exact snd_pairPt .., by rintro rfl; exact ⟨_,pairPt_fst_snd _⟩⟩

@[scoped effect] lemma pairing : GoalOf @SchAPI.pair := by
  eff_intro' R X Y Z f g
  eff_apply introHomGraph
  · eff
  · eff
  · eff
  · simp only [pair_pt]
    eff

@[scoped effect] lemma prodMapRule : GoalOf @SchAPI.prodMap := by
  eff_intro' R X X' Y Y' f g
  unfold prodMap; eff

lemma prodIsoRule : GoalOf @SchAPI.prodIso := by
  eff_intro' R X X' Y Y' e d
  eff_change getE (prodMap e.hom d.hom)
  eff


/-! ## Cartesian maps -/

@[local effect high] lemma bcArity :
    Can (RR R, RR S, ESCH R X, ALL u : Sp S ⟶ Sp R,
      getE (arity (X.baseChange u))) := by
  eff_intro' R S X u
  eff_change getE (arity X)
  eff

lemma shares_bc {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [IsLocalRing A]
    (X : SchFT R) [AGFrame X] (u : Sp S ⟶ Sp R) (s : (Sp S).pt A) (a b) :
    shares (X.baseChange u) s a b ↔ shares X (u.pt s) a b := by
  unfold shares
  symm
  exact ((X.cart u).pt_bijective (s := s)).2.exists

@[local effect] lemma bcData :
    Can (ER R, ER S, ESCH R X, INPUT u : Sp S ⟶ Sp R,
      schemeData (X.baseChange u)) := by
  eff_intro' R S X u
  eff_apply introScheme
  · eff
  · eff
  · eff_intro' A ρ G a b +ha +hb
    eff_change kTuple (ι := Vars X) G a at ha
    eff_change kTuple (ι := Vars X) G b at hb
    rw [shares_bc]
    eff_apply sharesP (s := u.pt (Sp.pt ρ))
    all_goals eff

@[scoped effect] lemma bc : GoalOf @SchAPI.bc := by
  eff_intro' R S X u
  eff_split
  · eff
  eff_apply introCart
  · eff
  · eff
  · eff
  · eff_intro' A ρ G x
    eff_change kNames G (X.baseChange u) x.1
    eff

lemma cartBase : GoalOf @SchAPI.cartBase := by
  eff_intro' R S u
  eff_apply introCart <;> eff

@[local effect] lemma cartComp : GoalOf @SchAPI.cartComp := by
  eff_intro' R S T X Y Z u v a b
  eff_rep
  rw [Cart.comp_hom]
  eff_apply mapComp (u := u)
  · exact a.over
  all_goals eff


@[local effect] lemma lifting :
    Can (ER R, ER S, ESCH R X Y, ESCH S X' Y',
      INPUT (u : Sp R ⟶ Sp S) (a : Cart u X X') (b : Cart u Y Y') (g : X' ⟶ Y'),
        getE (a.liftMap b g)) := by
  eff_intro' R S X Y X' Y' u a b g
  eff_apply introHomGraph
  · eff
  · eff
  · eff
  · eff_intro' A ρ G x y
    rw [← b.pt_bijective.1.eq_iff, (a.comm_liftMap b g).pt]
    eff

@[scoped effect] lemma cartMaps : GoalOf @SchAPI.cartMaps := by
  eff_intro' R S X Y X' Y' u a b
  eff_split
  · eff_intro f g
    eff_semi_via a.liftMap b g = f
    · eff
    · exact ⟨by rintro rfl; exact a.comm_liftMap b g, fun h => h.liftMap_eq⟩
  eff_split
  · eff
  eff_split
  · eff_intro e
    eff_change getE (a.liftMap b e.hom)
    eff
  eff_apply introCart
  · eff
  · eff
  · eff
  · simp only [Cart.prod_pt]; eff

lemma cartIso : GoalOf @SchAPI.cartIso := by
  eff_intro' R S X Y Z u a b
  unfold Cart.iso; eff

lemma bcf : GoalOf @SchAPI.bcf := by
  eff_intro' R S X Y u f
  unfold Hom.baseChange; eff


lemma carts [CatAPI] : GoalOf @SchAPI.carts := by
  eff_intro' R S X Y u
  eff_split
  · eff_enum fun e : X ≅ Y.baseChange u =>
      ((Cart.ofIso e).comp (Y.cart u)).cast (Category.id_comp u)
    · exact fun a => ⟨a.iso (Y.cart u), Cart.ext (a.iso_hom _)⟩
    · eff
    · eff
  · eff_intro a b
    eff_semi_via a.hom = b.hom
    · eff_apply mapEq
      · simp
      all_goals eff
    · exact ⟨Cart.ext, congrArg _⟩

end OAI.NumberTheory.Transcendence.Effective.SchProof
