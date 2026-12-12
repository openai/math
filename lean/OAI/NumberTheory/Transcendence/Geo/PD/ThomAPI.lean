module

public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.PD.Theta
public import OAI.NumberTheory.Transcendence.Geo.Betti.Purity
public import OAI.NumberTheory.Transcendence.Geo.PD.An
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! # The Thom isomorphism for smooth pairs

A pair of smooth schemes (with specified open complement)
has a canonical Thom isomorphism on Betti cohomology for each
complex fiber, by the topological Thom isomorphism. It respects
pullback in the same codimension when the closed-part square is
Cartesian, by simultaneous analytic normal coordinates.

We work under `Purity` (topological theorem) and `AnRegular`
(analytic spaces regular for Betti).
-/

@[expose] public section
noncomputable section

open CategoryTheory Set Topology OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{0}} {D U X : SFT S} {i : D ⟶ X} {j : U ⟶ X} {r : ℕ}
  {E V Y : SFT T} {k : E ⟶ Y} {l : V ⟶ Y}
  {s : S.pt ℂ} {t : T.pt ℂ}

variable (s) in
lemma ThomPair.pureSupport [AnRegular] (h : ThomPair i j r) :
    PureSupport r (range (i.an s)) where
  regular := AnRegular.regular X s
  regular_sub := (AnRegular.regular D s).homeomorph (h.closed_an s).isEmbedding.toHomeomorph
  closed := (h.closed_an s).isClosed_range
  normal x hx := by
    obtain ⟨n,e,he,c⟩ := h.exists_normal_chart hx
    exact ⟨_, _, _, _, e, he, c.mono fun _ h => ⟨rfl, h⟩⟩

lemma ThomPair.transverse (h : ThomPair i j r) (h' : ThomPair k l r)
    {f : X.X ⟶ Y.X} {g : D.X ⟶ E.X} (sq : IsPullback i.hom g f k.hom)
    {u : C(X.pt s, Y.pt t)} (hu : ∀ x, (u x).1 = f.pt x.1) :
    Transverse r (range (i.an s)) (range (k.an t)) u where
  preimage := have := h'.closed; preimage_range_an_of_pullback sq hu
  coord x hx := by
    obtain ⟨n,n',e,e',he,he',c,c',a⟩ := h.exists_common_normal_chart h' sq hu hx
    refine ⟨fun y => (e' y).1, ⟨_,_,_,e',he', c'.mono fun _ hy => ⟨rfl,hy⟩⟩,
      _,_,_,e,he, c.mono fun y hy => ⟨a y, ?_⟩⟩
    rw [a y] at hy; exact hy

variable {D' U' X' : SFT S} {i' : D' ⟶ X'} {j' : U' ⟶ X'}

lemma ThomPair.transverse_an (h : ThomPair i j r) (h' : ThomPair i' j' r) (s : S.pt ℂ)
    {f : X ⟶ X'} {g : D ⟶ D'} (sq : IsPullback i g f i') :
    Transverse r (range (i.an s)) (range (i'.an s)) (f.an s) :=
  h.transverse h' (isPullback_hom sq) (fun _ => rfl)

variable {R A : Type} [CommRing R] [CommRing A] {m n : ℤ}

namespace TruePair

variable (h : TruePair i j)

def closedEquiv (h : TruePair i j) (s : S.pt ℂ) (R : Type) [Ring R] (n : ℤ) :
    cohom R (Set.range (i.an s)) n ≃ₗ[R] cohom R (D.pt s) n :=
  LinearEquiv.ofBijective _ (pullH_bijective R _
    (isHomeomorph_subRep _ _ (h.closed_an s).isEmbedding rfl) n)

lemma closedEquiv_apply (x) :
    h.closedEquiv s R n x = pullH R (subRep (i.an s) _ rfl) n x := rfl

set_option backward.isDefEq.respectTransparency false in
lemma πH_supportEquiv (x) :
    πH R _ n (h.supportEquiv s R n x) = πH R _ n x := by
  rw [supportEquiv, subEquiv_apply, πH_relPullH, pullH_id]; rfl

lemma relPostH_supportEquiv (σ : R →+* A) (x) :
    relPostH _ σ.toSemilinearMap _ (h.supportEquiv s R n x) =
      h.supportEquiv s A n (relPostH _ σ.toSemilinearMap _ x) :=
  relPostH_subEquiv _ _ _ (h.open_an s).isEmbedding _ x

set_option backward.isDefEq.respectTransparency false in
lemma supportEquiv_cup {p : ℤ} (hp : p+m=n) (x) (y) :
    h.supportEquiv s R n (relCupRightH hp x y) =
      relCupRightH hp x (h.supportEquiv s R m y) := by
  rw [supportEquiv, subEquiv_apply, relPullH_relCupRightH, pullH_id]; rfl

variable (h' : TruePair k l) {f : C(X.pt s, Y.pt t)}

lemma relPullH_supportEquiv {p : C(U.pt s, V.pt t)}
    (w : f.comp (j.an s) = (l.an t).comp p)
    (hf : MapsTo f (Set.range (i.an s))ᶜ (Set.range (k.an t))ᶜ) (x) :
    relPullH R _ _ _ _ w n (h'.supportEquiv t R n x) =
      h.supportEquiv s R n (subPull R f hf n x) :=
  (subEquiv_subPull R _ _ (h.open_an s).isEmbedding (h.range_an s)
    _ _ (h'.open_an t).isEmbedding (h'.range_an t) f p w hf x).symm

lemma pullH_closedEquiv {g : C(D.pt s, E.pt t)}
    (w : f.comp (i.an s) = (k.an t).comp g)
    (hf : MapsTo f (Set.range (i.an s)) (Set.range (k.an t))) (x) :
    pullH R g n (h'.closedEquiv t R n x) =
      h.closedEquiv s R n (pullH R (subMap f hf) n x) := by
  have he : (subMap f hf).comp (subRep _ _ rfl) = (subRep _ _ rfl).comp g :=
    ContinuousMap.ext fun y => Subtype.ext (DFunLike.congr_fun w y)
  rw [closedEquiv_apply, closedEquiv_apply, ← pullH_comp_apply, ← pullH_comp_apply, he]

end TruePair

namespace ThomPair

variable (h : ThomPair i j r)

lemma πH_theta (s : S.pt ℂ) (R : Type) [CommRing R] :
    πH R _ _ (h.theta s R) = πH R _ _ (Betti.theta R r (range (i.an s))) :=
  h.toTruePair.πH_supportEquiv _

variable [Purity] [AnRegular]

/-- Thom isomorphism of the pair. -/
def thom (h : ThomPair i j r) (s : S.pt ℂ) (R : Type) [CommRing R] (w : m+2*r=n) :
    cohom R (D.pt s) m ≃ₗ[R] relCohom R (j.an s) n :=
  (h.toTruePair.closedEquiv s R m).symm ≪≫ₗ
    LinearEquiv.ofBijective _ ((h.pureSupport s).thom_bijective R w) ≪≫ₗ
    h.toTruePair.supportEquiv s R n

lemma thom_closedEquiv (w : m+2*r=n) (x) :
    h.thom s R w (h.toTruePair.closedEquiv s R m x) =
      h.toTruePair.supportEquiv s R n (Betti.thom R r _ w x) := by
  rw [thom, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

lemma thom_const (s : S.pt ℂ) (R : Type) [CommRing R] :
    h.thom s R (zero_add (2*(r : ℤ))) (constClass _ 1) = h.theta s R := by
  have hc : h.toTruePair.closedEquiv s R 0 (constClass _ 1) = constClass _ 1 :=
    pullH_constClass ..
  rw [← hc, thom_closedEquiv, (h.pureSupport s).thom_one]
  rfl

lemma projection (w : m+2*r=n) {p q d : ℤ} (hp : p+m=q) (hq : q+2*r=d)
    (x : cohom R (X.pt s) p) (y) :
    h.thom s R hq (cupH hp (pullH R (i.an s) p x) y) =
      relCupRightH (by omega) x (h.thom s R w y) := by
  obtain ⟨y,rfl⟩ := (h.toTruePair.closedEquiv s R m).surjective y
  have e : h.toTruePair.closedEquiv s R q
      (cupH hp (pullH R (subVal _) p x) y) =
      cupH hp (pullH R (i.an s) p x) (h.toTruePair.closedEquiv s R m y) := by
    rw [TruePair.closedEquiv_apply, pullH_cupH, ← pullH_comp_apply]; rfl
  rw [← e, thom_closedEquiv, thom_closedEquiv,
    (h.pureSupport s).projection w hp hq, TruePair.supportEquiv_cup]

lemma thom_pullH (w : m+2*r=n) (x) :
    h.thom s R w (pullH R (i.an s) m x) = relCupRightH w x (h.theta s R) := by
  rw [← thom_const, ← projection _ _ (add_zero m) w, cupH_one]

include h in
lemma subsingleton (s : S.pt ℂ) (R : Type) [CommRing R] (hn : n < 2*r) :
    Subsingleton (relCohom R (j.an s) n) :=
  have := (h.pureSupport s).subsingleton R hn
  (h.toTruePair.supportEquiv s R n).surjective.subsingleton

lemma relPostH_thom (σ : R →+* A) (w : m+2*r=n) (x) :
    relPostH _ σ.toSemilinearMap _ (h.thom s R w x) =
      h.thom s A w (postH _ σ.toSemilinearMap _ x) := by
  obtain ⟨x,rfl⟩ := (h.toTruePair.closedEquiv s R m).surjective x
  rw [thom_closedEquiv, TruePair.relPostH_supportEquiv,
    (h.pureSupport s).relPostH_thom, ← thom_closedEquiv,
    TruePair.closedEquiv_apply, TruePair.closedEquiv_apply, postH_pullH]

lemma relPostH_theta (s : S.pt ℂ) (σ : R →+* A) :
    relPostH _ σ.toSemilinearMap _ (h.theta s R) = h.theta s A := by
  rw [theta, TruePair.relPostH_supportEquiv, (h.pureSupport s).relPostH_theta]
  rfl

lemma relPullH_thom_of_transverse (h' : ThomPair k l r)
    {f : C(X.pt s, Y.pt t)} {g : C(D.pt s, E.pt t)} {p : C(U.pt s, V.pt t)}
    (hf : Transverse r (range (i.an s)) (range (k.an t)) f)
    (wg : f.comp (i.an s) = (k.an t).comp g) (wp : f.comp (j.an s) = (l.an t).comp p)
    (w : m+2*r=n) (x) :
    relPullH R _ _ _ _ wp n (h'.thom t R w x) =
      h.thom s R w (pullH R g m x) := by
  obtain ⟨x,rfl⟩ := (h'.toTruePair.closedEquiv t R m).surjective x
  rw [thom_closedEquiv, h.toTruePair.relPullH_supportEquiv _ wp hf.compl,
    h.toTruePair.pullH_closedEquiv _ wg hf.mapsTo, thom_closedEquiv]
  rw [(h.pureSupport s).subPull_thom w (h'.pureSupport t) hf]

lemma relPullH_theta_of_transverse (h' : ThomPair k l r) (R : Type) [CommRing R]
    {f : C(X.pt s, Y.pt t)} {p : C(U.pt s, V.pt t)}
    (hf : Transverse r (range (i.an s)) (range (k.an t)) f)
    (wp : f.comp (j.an s) = (l.an t).comp p) :
    relPullH R _ _ _ _ wp _ (h'.theta t R) = h.theta s R := by
  rw [theta, h.toTruePair.relPullH_supportEquiv _ wp hf.compl,
    (h.pureSupport s).subPull_theta R (h'.pureSupport t) hf]
  rfl

lemma relPullH_thom (h' : ThomPair i' j' r) (s : S.pt ℂ)
    {f : X ⟶ X'} {g : D ⟶ D'} {p : U ⟶ U'}
    (sq : IsPullback i g f i') (wp : j ≫ f = p ≫ j') (w : m+2*r=n) (x) :
    relPullH R _ _ _ _ (an_comm s wp) _ (h'.thom s R w x) =
      h.thom s R w (pullH R (g.an s) m x) :=
  h.relPullH_thom_of_transverse h' (h.transverse_an h' s sq) (an_comm s sq.w) _ w x

lemma relPullH_theta (h' : ThomPair i' j' r) (s : S.pt ℂ) (R : Type) [CommRing R]
    {f : X ⟶ X'} {g : D ⟶ D'} {p : U ⟶ U'}
    (sq : IsPullback i g f i') (wp : j ≫ f = p ≫ j') :
    relPullH R _ _ _ _ (an_comm s wp) _ (h'.theta s R) = h.theta s R := by
  exact h.relPullH_theta_of_transverse h' R (h.transverse_an h' s sq) _

/-! ### Local detection in degree 2r -/

/-- Local coefficient at a point of the support. -/
def coeff (h : ThomPair i j r) (R : Type) [CommRing R] (x : D.pt s) :
    relCohom R (j.an s) (2*r) →ₗ[R] R where
  toFun a := value x ((h.thom s R (zero_add _)).symm a)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' _ _ := by rw [map_smul, value_smul]; rfl

lemma coeff_ext {a b : relCohom R (j.an s) (2*r)}
    (hx : ∀ x, h.coeff R x a = h.coeff R x b) :
    a = b :=
  (h.thom s R (zero_add _)).symm.injective (value_ext hx)

lemma coeff_thom (x : D.pt s) (a) :
    h.coeff R x (h.thom s R (zero_add _) a) = value x a :=
  congrArg (value x) (LinearEquiv.symm_apply_apply ..)

lemma coeff_theta (x : D.pt s) :
    h.coeff R x (h.theta s R) = 1 := by
  rw [← thom_const, coeff_thom, value_constClass]

lemma coeff_relPullH (h' : ThomPair i' j' r)
    {f : X ⟶ X'} {g : D ⟶ D'} {p : U ⟶ U'}
    (sq : IsPullback i g f i') (wp : j ≫ f = p ≫ j') (x : D.pt s) (a) :
    h.coeff R x (relPullH R _ _ _ _ (an_comm s wp) _ a) = h'.coeff R (g.an s x) a := by
  obtain ⟨a,rfl⟩ := (h'.thom s R (zero_add _)).surjective a
  rw [h.relPullH_thom h' s sq wp, coeff_thom, coeff_thom]
  exact value_pull ..

lemma coeff_relPostH (σ : R →+* A) (x : D.pt s) (a) :
    h.coeff A x (relPostH _ σ.toSemilinearMap _ a) = σ (h.coeff R x a) := by
  obtain ⟨a,rfl⟩ := (h.thom s R (zero_add _)).surjective a
  rw [relPostH_thom, coeff_thom, coeff_thom]
  exact value_post σ.toAddMonoidHom a x

lemma coeff_joined {x y : D.pt s} (hxy : Joined x y) (a) :
    h.coeff R x a = h.coeff R y a :=
  value_joined _ hxy

lemma coeff_smul_theta [PathConnectedSpace (D.pt s)] (x : D.pt s) (a) :
    h.coeff R x a • h.theta s R = a := by
  refine h.coeff_ext fun y => ?_
  rw [map_smul, coeff_theta, smul_eq_mul, mul_one]
  exact h.coeff_joined (PathConnectedSpace.joined ..) _

lemma bijective_smul_theta (s : S.pt ℂ) (R : Type) [CommRing R]
    [PathConnectedSpace (D.pt s)] :
    Function.Bijective (fun c : R => c • h.theta s R) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (D.pt s))
  refine ⟨fun a b e => ?_, fun z => ⟨_, h.coeff_smul_theta x z⟩⟩
  have e := congrArg (h.coeff R x) e
  simpa only [map_smul, coeff_theta, smul_eq_mul, mul_one] using e

end ThomPair

end AlgebraicGeometry.SFT
