module

public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Geo.Topos.Subcomplex

/-!
# Extension by zero, pairs and clopen pieces of the interior

Small étale site. A `SchPair` here is a scheme with designated **closed subset**,
the boundary. We form its relative cohomology via extension by zero, with
operators cutting by arbitrary clopen subsets of the interior (the boundary's
open complement).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- Over a point whose center lies in an open subset, refine to a chart
entirely above the open subset. -/
lemma EtSite.refine_center {X : Scheme.{0}} {U : X.EtChart} {p : X.GeomPt}
    (x : p.Lift U.hom) {s : Set X} (hs : IsOpen s) (hp : p.center ∈ s) :
    ∃ (V : X.EtChart) (y : p.Lift V.hom) (i : V ⟶ U),
      (EtSite X).map i p y = x ∧ ∀ q : X.GeomPt, q.Lift V.hom → q.center ∈ s := by
  let W : X.Opens := ⟨s, hs⟩
  have hex (q : X.GeomPt) : Nonempty (q.Lift W.ι) ↔ q.center ∈ s := by
    rw [q.nonempty_lift_iff, W.range_ι]; rfl
  obtain ⟨t⟩ := (hex p).mpr hp
  obtain ⟨V, y, i, j, hi, -⟩ := (EtSite X).refine_pair (U := U) (V := Scheme.EtChart.of W.ι) x t
  exact ⟨V, y, i, hi, fun q z => (hex q).mp ⟨(EtSite X).map j q z⟩⟩

namespace Et

structure SchPair where
  X : Scheme.{0}
  boundary : Set X
  closed : IsClosed boundary

namespace SchPair

variable (P Q T : SchPair)

abbrev interior : Set P.X := P.boundaryᶜ

lemma isOpen_interior : IsOpen P.interior := P.closed.isOpen_compl

/-- Maps that send boundary into boundary. -/
@[ext] structure Hom where
  map : P.X ⟶ Q.X
  boundary : Set.MapsTo map P.boundary Q.boundary

/-- A clopen of the interior. -/
structure Cut where
  set : Set P.X
  subset' : set ⊆ P.interior
  isOpen' : IsOpen set
  isOpen_compl' : IsOpen (P.interior \ set)

variable {P Q T}

namespace Cut

instance : SetLike P.Cut P.X where
  coe c := c.set
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

@[simp] lemma mem_set (c : P.Cut) (x : P.X) : x ∈ c.set ↔ x ∈ c := .rfl

@[ext] lemma ext {c d : P.Cut} (h : ∀ x, x ∈ c ↔ x ∈ d) : c = d := SetLike.ext h

lemma subset (c : P.Cut) : (c : Set P.X) ⊆ P.interior := c.subset'

lemma isOpen (c : P.Cut) : IsOpen (c : Set P.X) := c.isOpen'

lemma isOpen_compl (c : P.Cut) : IsOpen (P.interior \ c) := c.isOpen_compl'

lemma inside {c : P.Cut} {x : P.X} (hx : x ∈ c) : x ∈ P.interior :=
  c.subset hx

lemma outside {c : P.Cut} {x : P.X} (hx : x ∈ P.boundary) : x ∉ c :=
  fun h => inside h hx

instance : Compl P.Cut where
  compl c := ⟨P.interior \ c, Set.sdiff_subset, c.isOpen_compl, by
    simpa using P.isOpen_interior.inter c.isOpen⟩

@[simp] lemma mem_compl (c : P.Cut) (x : P.X) :
    x ∈ cᶜ ↔ x ∈ P.interior ∧ x ∉ c := .rfl

@[simp] lemma compl_compl (c : P.Cut) : cᶜᶜ = c := by
  ext x
  rw [mem_compl, mem_compl]
  exact ⟨fun ⟨h, n⟩ => by_contra fun g => n ⟨h, g⟩, fun h => ⟨inside h, fun n => n.2 h⟩⟩

lemma closed_union_boundary (c : P.Cut) :
    IsClosed ((c : Set P.X) ∪ P.boundary) := by
  rw [← isOpen_compl_iff, Set.compl_union, Set.inter_comm]
  exact c.isOpen_compl

end Cut

def id (P : SchPair) : P.Hom P := ⟨𝟙 _, fun _ h => h⟩

def Hom.trans (f : P.Hom Q) (g : Q.Hom T) : P.Hom T :=
  ⟨f.map ≫ g.map, fun _ h => g.boundary (f.boundary h)⟩

@[simp] lemma id_map : P.id.map = 𝟙 _ := rfl

@[simp] lemma Hom.trans_map (f : P.Hom Q) (g : Q.Hom T) :
    (f.trans g).map = f.map ≫ g.map := rfl

section

variable (P) (A : CxSh (EtSite P.X))

/-- Extension by zero from the interior, as a subcomplex. -/
def bangSub : A.Subcomplex where
  stalk p := {
    obj _ := Cx.supported (p.center ∈ P.interior) _
    d_mem := by
      intro i j h x hx hp
      rw [hx hp, map_zero] }
  isOpen i := by
    intro U s hs p x hx
    by_cases hp : p.center ∈ P.interior
    · obtain ⟨V, y, f, hf, H⟩ := EtSite.refine_center x P.isOpen_interior hp
      exact ⟨_, _, _, hf, fun q z hn => (hn (H q z)).elim⟩
    · obtain ⟨V, y, f, hf, H⟩ := (A.sheets i).local_eq hs ((A.sheets i).good_zero U) x (hx hp)
      exact ⟨_, _, _, hf, fun q z _ => H q z⟩

lemma mem_bangSub (p : P.X.GeomPt) {i} (x : (A.stalk p).E i) :
    x ∈ P.bangSub A p i ↔ (p.center ∈ P.boundary → x = 0) :=
  imp_congr not_not .rfl

instance (R : Type*) [Ring R] [A.Scalar R] : (P.bangSub A).Stable R := by
  refine ⟨fun p => ⟨?_⟩⟩
  intro i r x hx hp
  rw [hx hp, smul_zero]

abbrev bang := (P.bangSub A).cx

lemma bang_ι_surjective {p : P.X.GeomPt} (hp : p.center ∈ P.interior) (i : ℤ) :
    Function.Surjective (((P.bangSub A).ι.app p).f i) :=
  fun x => ⟨⟨x, fun h => (h hp).elim⟩, rfl⟩

lemma bang_void {p : P.X.GeomPt} (hp : p.center ∈ P.boundary) (i : ℤ) :
    Subsingleton (((P.bang A).stalk p).E i) :=
  ⟨fun x y => Subtype.ext ((x.2 (not_not.mpr hp)).trans (y.2 (not_not.mpr hp)).symm)⟩

open Classical in
/-- Project to a piece. -/
def cutMap (c : P.Cut) : (P.bang A).Hom (P.bang A) where
  app p := if p.center ∈ c then .id _ else 0
  map i := by
    let a := (P.bang A).sheets i
    intro U s hs
    apply a.locality
    intro p x
    by_cases hp : p.center ∈ c
    · obtain ⟨V, y, f, hf, H⟩ := EtSite.refine_center x c.isOpen hp
      refine ⟨_, _, _, hf, (hs.res f).congr fun q z => ?_⟩
      simp [show q.center ∈ c from H q z]
    by_cases hin : p.center ∈ P.interior
    · obtain ⟨V, y, f, hf, H⟩ := EtSite.refine_center x c.isOpen_compl ⟨hin, hp⟩
      refine ⟨_, _, _, hf, (a.good_zero V).congr fun q z => ?_⟩
      simp [show q.center ∉ c from (H q z).2]
    obtain ⟨V, y, f, hf, H⟩ := a.local_eq hs (a.good_zero U) x
      ((P.bang_void A (not_not.mp hin) _).elim ..)

    refine ⟨_, _, _, hf, (a.good_zero V).congr fun q z => ?_⟩
    simp [H]

lemma cutMap_pos {c : P.Cut} {p : P.X.GeomPt} (hp : p.center ∈ c) :
    (P.cutMap A c).app p = .id _ := ite_eq_left hp

lemma cutMap_neg {c : P.Cut} {p : P.X.GeomPt} (hp : p.center ∉ c) :
    (P.cutMap A c).app p = 0 := ite_eq_right hp

lemma cutMap_linear (R : Type*) [Ring R] [A.Scalar R] (c : P.Cut) :
    (P.cutMap A c).Linear R := by
  intro p
  by_cases h : p.center ∈ c
  · rw [cutMap_pos _ _ h]; exact fun _ _ _ => rfl
  rw [cutMap_neg _ _ h]; intro i r x
  simp
end

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable (P) (R : Type*) [Ring R]

abbrev F := P.bang (coeff R P.X)

/-- Relative cohomology of a scheme/closed subset. -/
abbrev H (i : ℤ) := (P.F R).Rsections.H i

/-- Forget supports. -/
def π (i : ℤ) : P.H R i →ₗ[R] cohom R P.X i :=
  (P.bangSub (coeff R P.X)).ι.rg.HLinear ((P.bangSub _).linear_ι.rg) i

/-- Project onto the contribution of a clopen cut. -/
def cut (c : P.Cut) (i : ℤ) : P.H R i →ₗ[R] P.H R i :=
  (P.cutMap _ c).rg.HLinear ((P.cutMap_linear _ R c).rg) i

variable {P R}

namespace Hom


lemma mapsTo (f : P.Hom Q) (R : Type*) [Ring R] :
    (CxSh.Arrow.const (EtSite.map f.map) (.id _)).MapsTo
      (Q.bangSub (coeff R Q.X)) (P.bangSub (coeff R P.X)) := by
  intro p i x hx hp
  exact hx (not_not.mpr (f.boundary (not_not.mp hp)))

@[implicit_reducible] def arrow (f : P.Hom Q) (R : Type*) [Ring R] :
    (Q.F R).Arrow (P.F R) :=
  CxSh.Arrow.restrict _ (f.mapsTo R)

def pull (f : P.Hom Q) (R : Type*) [Ring R] (i : ℤ) :
    Q.H R i →ₗ[R] P.H R i :=
  (f.arrow R).rg.HLinear
    ((CxSh.Arrow.Linear.restrict (fun _ _ _ _ => rfl) (f.mapsTo R)).rg) i

variable (R)

lemma arrow_id : arrow P.id R = .id _ :=
  CxSh.Arrow.ext (EtSite.map_id ..) (fun _ => .refl _)

lemma arrow_trans (f : P.Hom Q) (g : Q.Hom T) :
    (f.trans g).arrow R = (f.arrow R).comp (g.arrow R) :=
  CxSh.Arrow.ext (EtSite.map_comp ..) (fun _ => .refl _)

lemma pull_apply (f : P.Hom Q) (i : ℤ) (x) :
    f.pull R i x = (f.arrow R).rg.H i x := rfl

@[simp] lemma pull_id (i : ℤ) : pull P.id R i = LinearMap.id := by
  ext; simp [pull_apply, arrow_id]

@[simp] lemma pull_trans (f : P.Hom Q) (g : Q.Hom T) (i : ℤ) :
    (f.trans g).pull R i = f.pull R i ∘ₗ g.pull R i := by
  ext; simp [pull_apply, arrow_trans, CxSh.Arrow.rg_comp]

end Hom

variable (P R)

lemma cut_apply (c : P.Cut) (i : ℤ) (x) :
    P.cut R c i x = (P.cutMap (coeff R P.X) c).rg.H i x := rfl

lemma π_apply (i : ℤ) (x) :
    P.π R i x = (P.bangSub (coeff R P.X)).ι.rg.H i x := rfl

attribute [local irreducible] Cx.Hom.H

lemma Hom.π_pull {P : SchPair} (f : P.Hom Q) (i : ℤ) (x) :
    P.π R i (f.pull R i x) = pullH R f.map i (Q.π R i x) := by
  rw [π_apply, π_apply, Hom.pull_apply, pullH_apply, Et.pull,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp,
    Hom.arrow, CxSh.Arrow.ι_restrict]

lemma cut_pull {P : SchPair} (f : P.Hom Q) (c : P.Cut) (d : Q.Cut)
    (h : ∀ x, f.map x ∈ Q.interior → (x ∈ c ↔ f.map x ∈ d)) (i : ℤ) (x) :
    P.cut R c i (f.pull R i x) = f.pull R i (Q.cut R d i x) := by
  have e : (P.cutMap _ c).arrow.comp (f.arrow R) =
      (f.arrow R).comp (Q.cutMap _ d).arrow := by
    refine CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) (fun p => heq_of_eq ?_)
    change ((P.cutMap _ c).app p).comp ((f.arrow R).app p) =
      ((f.arrow R).app p).comp ((Q.cutMap _ d).app (p.push f.map))
    by_cases hin : (p.push f.map).center ∈ Q.interior
    · by_cases hp : p.center ∈ c
      · rw [cutMap_pos _ _ hp, cutMap_pos Q]; rfl
        exact (h _ hin).mp hp
      · rw [cutMap_neg _ _ hp, cutMap_neg Q]
        · simp
        exact fun nh => hp ((h _ hin).mpr nh)
    · ext j v
      rw [(Q.bang_void (coeff R Q.X) (not_not.mp hin) j).elim v 0]
      simp
  rw [cut_apply, cut_apply, Hom.pull_apply, Hom.pull_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, e]

lemma cut_nested (c d : P.Cut) (h : ∀ x, x ∈ c → x ∈ d) (i : ℤ) (x) :
    P.cut R c i (P.cut R d i x) = P.cut R c i x ∧
      P.cut R d i (P.cut R c i x) = P.cut R c i x := by
  have e₁ : (P.cutMap (coeff R P.X) c).comp (P.cutMap _ d) = P.cutMap _ c := by
    refine CxSh.Hom.ext fun p => ?_
    by_cases hp : p.center ∈ c
    · simp [cutMap_pos _ _ (h _ hp)]
    · simp [cutMap_neg _ _ hp]
  have e₂ : (P.cutMap (coeff R P.X) d).comp (P.cutMap _ c) = P.cutMap _ c := by
    refine CxSh.Hom.ext fun p => ?_
    by_cases hp : p.center ∈ c
    · simp [cutMap_pos _ _ (h _ hp)]
    · simp [cutMap_neg _ _ hp]
  constructor
  · rw [cut_apply, cut_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
      ← CxSh.Hom.rg_comp, e₁, cut_apply]
  · rw [cut_apply, cut_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
      ← CxSh.Hom.rg_comp, e₂]

@[simp] lemma cut_cut (c : P.Cut) (i : ℤ) (x) :
    P.cut R c i (P.cut R c i x) = P.cut R c i x :=
  (P.cut_nested R c c (fun _ h => h) i x).1

lemma cut_compl (c : P.Cut) (i : ℤ) (x) :
    P.cut R cᶜ i x = x - P.cut R c i x := by
  have e : P.cutMap (coeff R P.X) cᶜ + P.cutMap _ c = .id _ := by
    refine CxSh.Hom.ext fun p => ?_
    by_cases hp : p.center ∈ c
    · simp [cutMap_pos _ _ hp, cutMap_neg _ _ (show p.center ∉ cᶜ from fun g => g.2 hp)]
    by_cases hin : p.center ∈ P.interior
    · simp [cutMap_neg _ _ hp, cutMap_pos _ _ (show p.center ∈ cᶜ from ⟨hin, hp⟩)]
    ext n y
    exact (P.bang_void _ (not_not.mp hin) n).elim ..
  rw [eq_sub_iff_add_eq, cut_apply, cut_apply, ← AddMonoidHom.add_apply, ← Cx.Hom.add_H,
    ← CxSh.Hom.rg_add, e, CxSh.Hom.rg_id, Cx.Hom.id_H]
  rfl

lemma cut_disjoint (c d : P.Cut) (h : ∀ x, x ∈ c → x ∉ d) (i : ℤ) (x) :
    P.cut R c i (P.cut R d i x) = 0 := by
  have e := (P.cut_nested R c dᶜ (fun _ hx => ⟨Cut.inside hx, h _ hx⟩) i x).1
  rw [cut_compl, map_sub] at e
  exact sub_eq_self.mp e

lemma sum_cut {I : Type*} [Fintype I] (c : I → P.Cut)
    (h : ∀ x ∈ P.interior, ∃! j, x ∈ c j) (i : ℤ) (x) :
    ∑ j, P.cut R (c j) i x = x := by
  have e : ∑ j, P.cutMap (coeff R P.X) (c j) = .id _ := by
    refine CxSh.Hom.ext fun p => ?_
    by_cases hp : p.center ∈ P.interior
    · let φ : (P.F R).Hom (P.F R) →+ ((P.F R).stalk p ⟶ₖ (P.F R).stalk p) :=
        ⟨⟨fun f => f.app p, rfl⟩, fun _ _ => rfl⟩
      change φ _ = _
      obtain ⟨j, hj, hj'⟩ := h _ hp
      rw [map_sum, Finset.sum_eq_single j]
      · exact P.cutMap_pos _ hj
      · intro k _ hk
        exact P.cutMap_neg _ fun hm => hk (hj' k hm)
      · simp
    · ext n y
      exact (P.bang_void _ (not_not.mp hp) n).elim ..
  let ψ : (P.F R).Hom (P.F R) →+ P.H R i :=
    AddMonoidHom.mk' (fun f => f.rg.H i x) (fun _ _ => by rw [CxSh.Hom.rg_add, Cx.Hom.add_H]; rfl)
  change ∑ j, ψ (P.cutMap (coeff R P.X) (c j)) = _
  rw [← map_sum, e]
  change (CxSh.Hom.id _).rg.H i x = _
  rw [CxSh.Hom.rg_id, Cx.Hom.id_H]; rfl

section Post

variable {R} {S T' : Type*} [Ring S] [Ring T']

lemma mapsTo_post (a : R →+ S) :
    (coeffPost P.X a).MapsTo (P.bangSub (coeff R P.X)) (P.bangSub (coeff S P.X)) := by
  intro p i x hx hp
  rw [hx hp, map_zero]

def postMap (a : R →+ S) : (P.F R).Hom (P.F S) :=
  (coeffPost P.X a).restrict (P.mapsTo_post a)

def post (a : R →+ S) (i : ℤ) : P.H R i →+ P.H S i := (P.postMap a).rg.H i

@[simp] lemma post_id (i : ℤ) : P.post (AddMonoidHom.id R) i = AddMonoidHom.id _ := by
  rw [post, show P.postMap (AddMonoidHom.id R) = .id _ from rfl,
    CxSh.Hom.rg_id, Cx.Hom.id_H]

lemma post_comp (b : S →+ T') (a : R →+ S) (i : ℤ) :
    P.post (b.comp a) i = (P.post b i).comp (P.post a i) := by
  rw [post, post, post, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp]; rfl

lemma π_post (a : R →+ S) (i : ℤ) (x) :
    P.π S i (P.post a i x) = (Et.post P.X a).H i (P.π R i x) := by
  rw [post, π_apply, π_apply, Et.post,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← CxSh.Hom.rg_comp, ← CxSh.Hom.rg_comp]; rfl

lemma Hom.post_pull {P : SchPair} (f : P.Hom Q) (a : R →+ S) (i : ℤ) (x) :
    P.post a i (f.pull R i x) = f.pull S i (Q.post a i x) := by
  have e : (P.postMap a).arrow.comp (f.arrow R) = (f.arrow S).comp (Q.postMap a).arrow :=
    CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) (fun _ => .refl _)
  rw [post, post, Hom.pull_apply, Hom.pull_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, e]

lemma post_cut (a : R →+ S) (c : P.Cut) (i : ℤ) (x) :
    P.post a i (P.cut R c i x) = P.cut S c i (P.post a i x) := by
  have e : (P.postMap a).comp (P.cutMap _ c) = (P.cutMap _ c).comp (P.postMap a) := by
    refine CxSh.Hom.ext fun p => ?_
    by_cases h : p.center ∈ c
    · simp [cutMap_pos _ _ h]
    · simp [cutMap_neg _ _ h]
  rw [post, cut_apply, cut_apply, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp, ← CxSh.Hom.rg_comp, e]

end Post

section Tower

open Deep

variable (p : ℕ) [Fact p.Prime]

abbrev tower (i : ℤ) : ATower.{1} p where
  X n := P.H (ZMod (p^n)) i
  kill n x := by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^n)), ZMod.natCast_self, zero_smul]
  map h := P.post ((ATower.base p).map h) i
  map_self {n} x := by
    have e : (ATower.base p).map (le_refl n) = AddMonoidHom.id _ := AddMonoidHom.ext
      (ATower.map_self _)
    rw [e, post_id]; rfl
  map_map h g x := by
    have e : ((ATower.base p).map h).comp ((ATower.base p).map g) =
        (ATower.base p).map (h.trans g) := AddMonoidHom.ext (ATower.map_map _ h g)
    rw [← AddMonoidHom.comp_apply, ← post_comp, e]

def πTower (i : ℤ) : (P.tower p i).Hom (Et.tower P.X p i) where
  f n := (P.π (ZMod (p^n)) i).toAddMonoidHom
  comm h x := (P.π_post ((ATower.base p).map h) i x).symm

def cutTower (c : P.Cut) (i : ℤ) : (P.tower p i).Hom (P.tower p i) where
  f n := (P.cut (ZMod (p^n)) c i).toAddMonoidHom
  comm h x := P.post_cut ((ATower.base p).map h) c i x

@[simp] lemma πTower_f (i : ℤ) (n : ℕ) :
    (P.πTower p i).f n = (P.π (ZMod (p^n)) i).toAddMonoidHom := rfl

@[simp] lemma cutTower_f (c : P.Cut) (i : ℤ) (n : ℕ) :
    (P.cutTower p c i).f n = (P.cut (ZMod (p^n)) c i).toAddMonoidHom := rfl

variable {P}

def Hom.pullTower (f : P.Hom Q) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    (Q.tower p i).Hom (P.tower p i) where
  f n := (f.pull (ZMod (p^n)) i).toAddMonoidHom
  comm h x := f.post_pull ((ATower.base p).map h) i x

@[simp] lemma Hom.pullTower_f (f : P.Hom Q) (i : ℤ) (n : ℕ) :
    (f.pullTower p i).f n = (f.pull (ZMod (p^n)) i).toAddMonoidHom := rfl

@[simp] lemma pullTower_id (i : ℤ) : P.id.pullTower p i = ATower.Hom.id _ := by
  ext; simp

@[simp] lemma pullTower_trans (f : P.Hom Q) (g : Q.Hom T) (i : ℤ) :
    (f.trans g).pullTower p i = (f.pullTower p i).comp (g.pullTower p i) := by
  ext; simp

lemma Hom.π_pullTower (f : P.Hom Q) (i : ℤ) :
    (P.πTower p i).comp (f.pullTower p i) =
      (Et.pullTower p i f.map).comp (Q.πTower p i) := by
  ext; simp [Hom.π_pull]

end Tower

variable {P}

lemma Hom.cut_pull_cut_of (f : P.Hom Q) (c : P.Cut) (d : Q.Cut)
    (h : ∀ x, x ∈ c → f.map x ∈ Q.interior → f.map x ∈ d) (i : ℤ) (x) :
    P.cut R c i (f.pull R i (Q.cut R d i x)) = P.cut R c i (f.pull R i x) := by
  have e : (P.cutMap _ c).arrow.comp ((f.arrow R).comp (Q.cutMap _ d).arrow) =
      (P.cutMap _ c).arrow.comp (f.arrow R) := by
    refine CxSh.Arrow.ext (congrArg (Geom.comp · (.id _)) (Geom.id_comp _)) fun p => heq_of_eq ?_
    change ((P.cutMap _ c).app p).comp
        (((f.arrow R).app p).comp ((Q.cutMap _ d).app (p.push f.map))) =
      ((P.cutMap _ c).app p).comp ((f.arrow R).app p)
    by_cases hin : (p.push f.map).center ∈ Q.interior
    · by_cases hp : p.center ∈ c
      · rw [cutMap_pos Q]; rfl
        exact h _ hp hin
      · simp [cutMap_neg _ _ hp]
    · ext j v
      rw [(Q.bang_void (coeff R Q.X) (not_not.mp hin) j).elim v 0]
      simp
  rw [cut_apply, cut_apply, cut_apply, Hom.pull_apply, Hom.pull_apply,
    ← AddMonoidHom.comp_apply ((f.arrow R).rg.H i),
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
    ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, e]

lemma Hom.cut_pull_cut_disjoint (f : P.Hom Q) (c : P.Cut) (d : Q.Cut)
    (h : ∀ x, x ∈ c → f.map x ∉ d) (i : ℤ) (x) :
    P.cut R c i (f.pull R i (Q.cut R d i x)) = 0 := by
  have e := f.cut_pull_cut_of R c dᶜ (fun _ hx hi => ⟨hi, h _ hx⟩) i x
  rw [cut_compl, map_sub, map_sub] at e
  exact sub_eq_self.mp e

instance : Top P.Cut where
  top := ⟨P.interior, le_rfl, P.isOpen_interior, by simp⟩

@[simp] lemma Cut.mem_top (x : P.X) : x ∈ (⊤ : P.Cut) ↔ x ∈ P.interior := .rfl

@[simp] lemma cut_top (i : ℤ) (x) : P.cut R ⊤ i x = x := by
  simpa using P.sum_cut R (fun _ : Unit => ⊤)
    (fun _ hx => ⟨(), hx, fun _ _ => Subsingleton.elim ..⟩) i x

end SchPair
end Et
end OAI.NumberTheory.Transcendence
