module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Support
public import OAI.NumberTheory.Transcendence.Geo.Betti.Tautness
public import OAI.NumberTheory.Transcendence.Geo.Betti.ThetaCoeff

/-!
# Support cup specification and API

Assembly node `SupportProducts`. Use `SupportPair` as receiver.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace OAI.NumberTheory.Transcendence.Betti

class SupportProducts : Prop extends Tautness where
  exists_cup {X D U : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
    {b : C(D, X)} {j : C(U, X)} (p : SupportPair b j)
    (R : Type) [CommRing R] {i k l : ℤ} (h : i+k=l) :
    ∃ a, IsSupportCup (R := R) b j h a

variable {X D U Y E V : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace V]
  {i k l : ℤ} {R : Type} {W : Set X} {S : Set Y}

section FromSub

variable [Ring R] (b : C(D, X)) (g : range b ⊆ W)

lemma fromSub_val {W' : Set X} (g : range (subVal W') ⊆ W) :
    fromSub R (subVal W') g i = subForget R
      (show W' ⊆ W from fun x hx => g ⟨⟨x,hx⟩,rfl⟩) i := rfl

lemma fromSub_forget {W' : Set X} (e : W ⊆ W') (x : subH R W' i) :
    fromSub R b g i (subForget R e i x) = fromSub R b (g.trans e) i x :=
  relPullH_comp_apply ..

lemma fromSub_range (h : IsEmbedding b) (e : range b = W) (x : subH R W i) :
    fromSub R b e.le i x = subEquiv R b W h e i x := rfl

set_option backward.isDefEq.respectTransparency false in
lemma πH_fromSub (x : subH R W i) :
    πH R b i (fromSub R b g i x) = πH R (subVal W) i x := by
  rw [fromSub, πH_relPullH]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma relPullH_fromSub (c : C(E, Y)) (d : range c ⊆ S)
    (f : C(X, Y)) (r : C(D, E)) (e : f.comp b = c.comp r) (m : MapsTo f W S)
    (x : subH R S i) :
    relPullH R b c f r e i (fromSub R c d i x) =
      fromSub R b g i (subPull R f m i x) := by
  have sq : (subMap f m).comp (toSub b g) = (toSub c d).comp r :=
    ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun e x)
  simp only [fromSub, subPull_def, relPullH_comp_apply, sq, ContinuousMap.id_comp,
    ContinuousMap.comp_id]

lemma lift_fromSub [Tautness] (hX : BettiRegular X) (hD : BettiRegular D)
    (hb : IsEmbedding b) (x : relCohom R b i) :
    ∃ W : Set X, IsOpen W ∧ ∃ g : range b ⊆ W, ∃ y, fromSub R b g i y = x := by
  obtain ⟨x,rfl⟩ := (subEquiv R b _ hb rfl i).surjective x
  obtain ⟨W,hW,d,y,rfl⟩ := Tautness.lift hX (hD.homeomorph hb.toHomeomorph) x
  exact ⟨W,hW,d,y,(fromSub_forget b subset_rfl d y).symm⟩

end FromSub

variable [CommRing R] (h : i+k=l)

set_option backward.isDefEq.respectTransparency false in
lemma fromSub_cup (b : C(D, X)) (g : range b ⊆ W) (x : cohom R X i) (y : subH R W k) :
    fromSub R b g l (relCupRightH h x y) =
      relCupRightH h x (fromSub R b g k y) := by
  rw [fromSub, relPullH_relCupRightH, pullH_id, fromSub]
  rfl

variable {A : Type} [CommRing A]

lemma relPostH_fromSub (b : C(D, X)) (g : range b ⊆ W) (σ : R →+* A) (y : subH R W k) :
    relPostH b σ.toSemilinearMap k (fromSub R b g k y) =
      fromSub A b g k (relPostH _ σ.toSemilinearMap k y) :=
  relPostH_relPullH ..

namespace SupportPair

variable {b : C(D, X)} {j : C(U, X)}

lemma val {D : Set X} (hX : BettiRegular X) (hD : BettiRegular D)
    (hj : IsOpenEmbedding j) (cov : Dᶜ ⊆ range j) : SupportPair (subVal D) j :=
  ⟨hX,hD,.subtypeVal,hj,fun _ hx => cov fun hd => hx ⟨⟨_,hd⟩,rfl⟩⟩

lemma compl (hX : BettiRegular X) (hW : BettiRegular W) (c : IsClosed W) :
    SupportPair (subVal W) (subVal Wᶜ) :=
  val hX hW c.isOpen_compl.isOpenEmbedding_subtypeVal (fun _ hx => ⟨⟨_,hx⟩,rfl⟩)

variable (p : SupportPair b j)
include p

lemma near (g : range b ⊆ W) (hW : IsOpen W) : NearSupp W j :=
  ⟨hW,p.openEmbedding,(compl_subset_compl.mpr g).trans p.cover⟩

lemma lift [Tautness] (y : relCohom R b k) :
    ∃ W : Set X, NearSupp W j ∧ ∃ g : range b ⊆ W, ∃ z, fromSub R b g k z = y := by
  obtain ⟨W,o,g,l⟩ := lift_fromSub b p.regular p.regular_bd p.embedding y
  exact ⟨W,p.near g o,g,l⟩

variable [SupportProducts]

variable (R) in
theorem isSupportCup : IsSupportCup b j h (supportCup (R := R) b j h) :=
  Classical.epsilon_spec (SupportProducts.exists_cup p R h)

theorem supportCup_fromSub (g : range b ⊆ W) (hw : NearSupp W j)
    (x : cohom R U i) (y : subH R W k) :
    supportCup b j h x (fromSub R b g k y) = fromSub R b g l (hw.cup h x y) :=
  p.isSupportCup R h g hw x y

lemma unique {h : i+k=l} {a} (ha : IsSupportCup (R := R) b j h a) :
    a = supportCup b j h := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨W,hw,g,y,rfl⟩ := p.lift y
  rw [ha g hw, p.supportCup_fromSub h g hw]

lemma supportCup_pullH (x : cohom R X i) (y : relCohom R b k) :
    supportCup b j h (pullH R j i x) y = relCupRightH h x y := by
  obtain ⟨W,hw,g,y,rfl⟩ := p.lift y
  rw [p.supportCup_fromSub h g hw, hw.cup_pullH, fromSub_cup]

lemma supportCup_one (y : relCohom R b k) :
    supportCup b j (zero_add k) (constClass U 1) y = y := by
  rw [← pullH_constClass R j, p.supportCup_pullH, relCupRightH_one]

lemma supportCup_assoc {m n d : ℤ} (a : k+m=n) (s : l+m=d)
    (x : cohom R U i) (y : cohom R U k) (z : relCohom R b m) :
    supportCup b j s (cupH h x y) z =
      supportCup b j (by omega) x (supportCup b j a y z) := by
  obtain ⟨W,hw,g,z,rfl⟩ := p.lift z
  rw [p.supportCup_fromSub _ g hw, p.supportCup_fromSub _ g hw, p.supportCup_fromSub _ g hw]
  refine congrArg _ ((hw.bijective R d).1 ?_)
  rw [hw.cup_spec, hw.cup_spec, hw.cup_spec, relCupH_assoc_right h a s]

theorem relPullH_supportCup {c : C(E, Y)} {j' : C(V, Y)} (q : SupportPair c j')
    (f : C(X, Y)) (r : C(D, E)) (e : f.comp b = c.comp r)
    (t : C(U, V)) (sq : f.comp j = j'.comp t)
    (x : cohom R V i) (y : relCohom R c k) :
    relPullH R b c f r e l (supportCup c j' h x y) =
      supportCup b j h (pullH R t i x) (relPullH R b c f r e k y) := by
  obtain ⟨S,hs,d,y,rfl⟩ := q.lift y
  have g : range b ⊆ f ⁻¹' S := by
    rintro _ ⟨z,rfl⟩
    exact d ⟨r z,(DFunLike.congr_fun e z).symm⟩
  have hw := p.near g (hs.isOpen.preimage f.continuous)
  rw [q.supportCup_fromSub _ d hs,
    relPullH_fromSub _ g _ _ _ _ _ (mapsTo_preimage f S),
    relPullH_fromSub _ g _ _ _ _ _ (mapsTo_preimage f S),
    p.supportCup_fromSub _ g hw, hs.subPull_cup hw f _ t sq.symm]

/-- Restrict to a pair mapping into the open. -/
lemma relPullH_supportCup_factor {c : C(E, Y)}
    (t : C(Y, U)) (r : C(E, D)) (e : (j.comp t).comp c = b.comp r)
    (x : cohom R U i) (y : relCohom R b k) :
    relPullH R c b (j.comp t) r e l (supportCup b j h x y) =
      relCupRightH h (pullH R t i x) (relPullH R c b (j.comp t) r e k y) := by
  obtain ⟨W,hw,g,y,rfl⟩ := p.lift y
  have d : range c ⊆ j.comp t ⁻¹' W := by
    rintro _ ⟨z,rfl⟩
    exact g ⟨r z,(DFunLike.congr_fun e z).symm⟩
  rw [p.supportCup_fromSub _ g hw,
    relPullH_fromSub _ d _ _ _ _ _ (mapsTo_preimage _ W),
    relPullH_fromSub _ d _ _ _ _ _ (mapsTo_preimage _ W),
    hw.subPull_cup_of_factor _ _ t rfl, fromSub_cup]

lemma pullH_πH_supportCup (x : cohom R U i) (y : relCohom R b k) :
    pullH R j l (πH R b l (supportCup b j h x y)) =
      cupH h x (pullH R j k (πH R b k y)) := by
  obtain ⟨W,hw,g,y,rfl⟩ := p.lift y
  rw [p.supportCup_fromSub _ g hw, πH_fromSub, πH_fromSub,
    ← πH_subPull j (mapsTo_preimage _ W), ← πH_subPull j (mapsTo_preimage _ W),
    hw.cup_spec, πH_relCupRightH]

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility shrinking open (extending support). -/
lemma supportCup_shrink {c : C(E, X)} {j' : C(V, X)} (q : SupportPair c j')
    (r : C(D, E)) (e : b = c.comp r) (t : C(V, U)) (sq : j' = j.comp t)
    (x : cohom R U i) (y : relCohom R c k) :
    relPullH R b c (.id X) r e l (supportCup c j' h (pullH R t i x) y) =
      supportCup b j h x (relPullH R b c (.id X) r e k y) := by
  have q' : SupportPair c j :=
    ⟨q.regular,q.regular_bd,q.embedding,p.openEmbedding,q.cover.trans (sq ▸ range_comp_subset_range t j)⟩
  have he := q.relPullH_supportCup h q' (.id X) (.id E) rfl t sq x y
  rw [relPullH_id,relPullH_id, LinearMap.id_apply, LinearMap.id_apply] at he
  rw [← he, p.relPullH_supportCup h q' _ _ _ (.id U) rfl, pullH_id]
  rfl

lemma relPostH_supportCup (σ : R →+* A) (x : cohom R U i) (y : relCohom R b k) :
    relPostH b σ.toSemilinearMap l (supportCup b j h x y) =
      supportCup b j h (postH _ σ.toSemilinearMap i x) (relPostH b σ.toSemilinearMap k y) := by
  obtain ⟨W,hw,g,y,rfl⟩ := p.lift y
  rw [p.supportCup_fromSub _ g hw, relPostH_fromSub, relPostH_fromSub,
    p.supportCup_fromSub _ g hw, NearSupp.relPostH_cup]

end SupportPair

end OAI.NumberTheory.Transcendence.Betti
