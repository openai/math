module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
public import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
public import OAI.NumberTheory.Transcendence.Arith.Galois
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Generization paths and the absolute Galois group

A generization gives a path, because generizations act naturally on all
sheets and bijectively on local systems. In particular a field embedding
between geometric points gives an étale path (of course not all paths
are so obtained in general).

For use on the measuring line over ℚ, we identify étale paths over
Spec ℚ with embeddings on the algebraic numbers. Thus each path over
a ℚ-algebra, with starting field algebraic over ℚ, determines such a
field embedding (the `inc` of trace kits).

Also:
* compatibility with transport of roots;
* realizing an equivariant label on a cover by a regular function;
* a lemma on carrying roots of unity on a family of endpoints.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace Site.Gen

variable {S T : Site} {x y z : S.pt}
variable (g : S.Gen x y)
variable {A : S.pt → Type*} {a : Sheets A}

theorem bijective_of_local (ha : a.IsLocal) : Function.Bijective (g.act a) := by
  obtain ⟨U, t, e, he⟩ := ha.frame x
  have : g.act a = e y (g.on t) := funext fun v => by
    simpa [he] using g.act_good (e.good v) t
  rw [this]
  exact Equiv.bijective _

def path : S.FPath x y where
  test t := .ofBijective _ (g.bijective_of_local t.isLocal)
  natural := g.act_nat

theorem path_tr (ha : a.Lisse) (v : A x) : g.path.tr ha v = g.act a v :=
  (ha.model.equiv y).symm_apply_eq.mpr (g.act_map ha.model.to_map v)

@[simp] theorem id_path : (Gen.id x).path = .refl x := by ext; simp [path_tr]

theorem comp_path (h : S.Gen y z) : (h.comp g).path = g.path.trans h.path := by
  ext; simp [path_tr, comp_act]

theorem ofEq_path (e : x = y) : (Gen.ofEq e).path = .cast e := by
  cases e
  exact id_path

theorem sendPath_path (f : Geom S T) : f.sendPath g.path = (g.push f).path := by
  ext; rw [Geom.sendPath_tr, path_tr, path_tr, push_act]

end Site.Gen

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

open Site OverPoint EtSite

variable {X Y : Scheme.{0}}

/-- Morphism of geometric points (in field direction). -/
@[ext]
structure EtEmbedding (x y : X.GeomPt) where
  hom : x.Ω →+* y.Ω
  comm : Sp.map hom ≫ x.hom = y.hom

namespace EtEmbedding

section

variable {x y z : X.GeomPt}

def id (x : X.GeomPt) : EtEmbedding x x :=
  ⟨RingHom.id _, by rw [Sp.map_id, Category.id_comp]⟩

def comp (h : EtEmbedding y z) (g : EtEmbedding x y) : EtEmbedding x z :=
  ⟨h.hom.comp g.hom, by rw [Sp.map_comp, Category.assoc, g.comm, h.comm]⟩

variable (g : EtEmbedding x y)

def push (f : X ⟶ Y) : EtEmbedding (x.push f) (y.push f) :=
  ⟨g.hom, by change _ ≫ x.hom ≫ f = _; rw [← Category.assoc, g.comm]⟩

def gen : (EtSite X).Gen x y := .ofField _ g.comm

@[simp] theorem id_gen : (id x).gen = .id _ := by
  unfold gen id
  simp

theorem comp_gen (h : EtEmbedding y z) : (h.comp g).gen = h.gen.comp g.gen := by
  unfold gen comp
  rw [← Gen.ofField_comp]
  simp [Sp.map_comp]

def path : EtPath x y := g.gen.path

@[simp] theorem id_path : (id x).path = .refl _ := by simp [path]

theorem comp_path (h : EtEmbedding y z) : (h.comp g).path = g.path.trans h.path := by
  rw [path, comp_gen, Gen.comp_path]
  rfl

theorem sendPath_path (f : X ⟶ Y) :
    (EtSite.map f).sendPath g.path = (g.push f).path := by
  rw [path, Gen.sendPath_path, gen, Gen.ofField_push]; rfl

end

variable {x y : (Sp R).GeomPt}

def ofRing (f : x.Ω →+* y.Ω) (h : f.comp x.rv = y.rv) : EtEmbedding x y :=
  ⟨f, by rw [← x.map_rv, ← Sp.map_comp, h, map_rv]⟩

variable (g : EtEmbedding x y)

theorem hom_comp_rv : g.hom.comp x.rv = y.rv := by
  apply Function.LeftInverse.injective Sp.pre_map
  rw [Sp.map_comp, map_rv, g.comm, map_rv]

variable [Algebra R A] [Algebra.Etale R A]


theorem act_sol (s : Sol x.rv A) (a : A) :
    g.gen.act (sol R A) s a = g.hom (s a) := by
  obtain ⟨t, rfl⟩ := x.liftSol.surjective s
  have e := g.gen.act_good affGood_sol t
  rw [e]
  change (g.gen.on (U := affine R A) t).up.rv a = _
  have eq : (g.gen.on (U := affine R A) t).up.rv = g.hom.comp t.up.rv := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [map_rv, Sp.map_comp, map_rv]
    exact Gen.ofField_on _ g.comm _
  rw [eq]; rfl

variable [ConnectedSpace (PrimeSpectrum R)]

theorem path_trSol [Module.Finite R A] (s : Sol x.rv A) (a : A) :
    g.path.trSol s a = g.hom (s a) := by
  rw [path, FPath.trSol, Gen.path_tr, act_sol]

theorem path_root (P : EtRoot R) (s : P.Roots x) :
    (P.tr g.path s).val = g.hom s := by
  obtain ⟨t, e, e'⟩ := P.moves_tr g.path s
  rw [e', path_trSol, ← e]

end EtEmbedding

namespace Site.FPath

open Topology Filter

variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y : (EtSite (Sp R)).pt}

theorem nhds_basis_sol {U : Set (EtPath x y)} (g : EtPath x y) (hU : U ∈ 𝓝 g) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (s : Sol x.rv A),
      ∀ k : EtPath x y, k.trSol s = g.trSol s → k ∈ U := by
  obtain ⟨t, v, hv⟩ := nhds_basis g hU
  obtain ⟨A, _, _, _, _, e, he⟩ := t.lisse.represent
  refine ⟨A, _, _, inferInstance, inferInstance, e x v, fun k ek => hv k ((e y).injective ?_)⟩
  rw [trSol, trSol, tr_map _ t.lisse _ he, tr_map _ t.lisse _ he] at ek
  exact ek

theorem continuous_of_trSol {Z : Type*} [TopologicalSpace Z] {f : Z → EtPath x y}
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A) z, ∀ᶠ w in 𝓝 z, (f w).trSol s = (f z).trSol s) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z U hU
  obtain ⟨A, _, _, _, _, s, hs⟩ := nhds_basis_sol (f z) hU
  exact (h A s z).mono fun w => hs (f w)

end Site.FPath


namespace EtEmbedding

variable {x y : (EtSite (Sp ℚ)).pt}

def rat (f : x.Ω →+* y.Ω) : EtEmbedding x y := ofRing f (Subsingleton.elim ..)

section

variable (x) [CharZero x.Ω]

def ofGal (σ : Gal(x.Ω/ℚ)) : EtEmbedding x x := rat σ.toRingEquiv.toRingHom

def absLoop : Gal(x.Ω/ℚ) →* EtPath x x where
  toFun σ := (ofGal x σ).path
  map_one' := id_path
  map_mul' σ τ := comp_path (ofGal x τ) (ofGal x σ)

variable [IsAlgClosure ℚ x.Ω]

theorem continuous_absLoop : Continuous (absLoop x) := by
  refine FPath.continuous_of_trSol ?_
  intro A _ _ _ _ s σ
  let f (τ) : A →ₐ[ℚ] x.Ω :=
    Sol.equivAlgHom (((absLoop x τ).trSol s).ofEq (Subsingleton.elim ..))
  let b := Module.finBasis ℚ A
  filter_upwards [Filter.eventually_all.mpr fun i =>
    eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (s (b i))) σ] with τ hτ
  have e : (f τ).toLinearMap = (f σ).toLinearMap := b.ext fun i => by
    change (ofGal x τ).path.trSol s _ = (ofGal x σ).path.trSol s _
    rw [path_trSol, path_trSol]
    exact hτ i
  have := DFunLike.congr_fun e
  exact Sol.ext this

theorem surjective_absLoop : Function.Surjective (absLoop x) := by
  intro g
  apply (isCompact_range (continuous_absLoop x)).isClosed.closure_subset
  refine EtSite.dense (absLoop x).range ?_ g
  intro A _ _ _ _ s h
  let s' : A →ₐ[ℚ] x.Ω := Sol.equivAlgHom (s.ofEq (Subsingleton.elim ..))
  let f := Algebra.ofId ℚ x.Ω
  have hr (a : A) : s' a ∈ f.range :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (s a)).mpr fun σ => by
      rw [show σ (s a) = _ from ((ofGal x σ).path_trSol s a).symm,
        h (ofGal x σ).path ⟨σ, rfl⟩]
  let e := AlgEquiv.ofInjective f f.injective
  refine ⟨e.symm.toAlgHom.comp (s'.codRestrict _ hr), Sol.ext fun a => ?_⟩
  change x.rv (e.symm ⟨s' a, hr a⟩) = _
  rw [DFunLike.congr_fun (Subsingleton.elim x.rv (algebraMap ℚ x.Ω))]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨s' a, hr a⟩)

end

variable [CharZero x.Ω] [IsAlgClosure ℚ x.Ω]

open Polynomial


theorem path_injective : Function.Injective (path (x := x) (y := y)) := by
  intro g k e
  ext a
  let p := minpoly ℚ a
  have ha := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral
  have hp : p.Monic := minpoly.monic ha
  have he : eval₂ x.rv a p = 0 := by
    rw [Subsingleton.elim x.rv (algebraMap ℚ x.Ω), ← aeval_def]
    exact minpoly.aeval ..
  let s : Sol x.rv (AdjoinRoot p) :=
    ⟨AdjoinRoot.lift _ _ he, fun _ => AdjoinRoot.lift_of ..⟩
  have : Algebra.Etale ℚ (AdjoinRoot p) :=
    EtRoot.etale_adjoinRoot p hp (minpoly.irreducible ha).separable
  have : Module.Finite ℚ (AdjoinRoot p) :=
    .of_basis (AdjoinRoot.powerBasis' hp).basis
  have hs : s (AdjoinRoot.root p) = a := AdjoinRoot.lift_root (h := he) ..
  rw [← hs, ← path_trSol, ← path_trSol, e]


theorem path_surjective : Function.Surjective (path (x := x) (y := y)) := by
  intro g
  let := y.rv.toAlgebra
  let t : x.Ω →ₐ[ℚ] y.Ω := IsAlgClosed.lift
  let e : EtEmbedding x y := rat t.toRingHom
  obtain ⟨σ, h⟩ := surjective_absLoop x (g.trans e.path.symm)
  change (ofGal x σ).path = _ at h
  exact ⟨e.comp (ofGal x σ), by rw [comp_path, h, FPath.trans_assoc,
    FPath.symm_trans, FPath.trans_refl]⟩

/-- Étale paths over Spec ℚ out of an algebraic closure give field embeddings. -/
def absolute : EtPath x y ≃ EtEmbedding x y :=
  (Equiv.ofBijective _ ⟨path_injective, path_surjective⟩).symm

@[simp] theorem absolute_path (g : EtEmbedding x y) : absolute g.path = g :=
  absolute.apply_symm_apply g

@[simp] theorem path_absolute (g : EtPath x y) : (absolute g).path = g :=
  absolute.symm_apply_apply g

theorem injective_absLoop : Function.Injective (absLoop x) := by
  intro σ τ e
  have h : ofGal x σ = ofGal x τ := path_injective e
  have := DFunLike.congr_fun (congrArg hom h)
  exact AlgEquiv.ext this

variable (x)

/-- The fundamental group of Spec ℚ at an algebraic closure. -/
def fundamental : EtPath x x ≃* Gal(x.Ω/ℚ) :=
  (MulEquiv.ofBijective (absLoop x) ⟨injective_absLoop, surjective_absLoop x⟩).symm

theorem path_fundamental (g : EtPath x x) : (ofGal x (fundamental x g)).path = g :=
  (fundamental x).symm_apply_apply _

theorem fundamental_path (σ : Gal(x.Ω/ℚ)) :
    fundamental x (ofGal x σ).path = σ :=
  (fundamental x).apply_symm_apply _

theorem continuous_fundamental : Continuous (fundamental x) :=
  have h : Continuous (fundamental x).symm.toEquiv := continuous_absLoop x
  h.homeoOfEquivCompactToT2.symm.continuous

end EtEmbedding

namespace EtSite

open EtEmbedding

variable (d : X ⟶ Sp ℚ)
variable {x y z : (EtSite X).pt} [CharZero x.Ω] [IsAlgClosure ℚ x.Ω]

local instance mapCharZero (x : (EtSite X).pt) [CharZero x.Ω] :
    CharZero ((map d) x).Ω := inferInstanceAs (CharZero x.Ω)

local instance mapIsAlgClosure (x : (EtSite X).pt) [CharZero x.Ω] [IsAlgClosure ℚ x.Ω] :
    IsAlgClosure ℚ ((map d) x).Ω := inferInstanceAs (IsAlgClosure ℚ x.Ω)

def conjugation (g : EtPath x y) : EtEmbedding ((map d) x) ((map d) y) :=
  absolute ((map d).sendPath g)

set_option maxHeartbeats 1000000 in
theorem path_conjugation (g : EtPath x y) :
    (conjugation d g).path = (map d).sendPath g :=
  path_absolute _

/-- Embedding of constants attached to a path. -/
def inc (g : EtPath x y) : x.Ω →+* y.Ω :=
  (conjugation d g).hom

theorem inc_eq (g : EtPath x y) (i : EtEmbedding ((map d) x) ((map d) y))
    (e : (map d).sendPath g = i.path) : inc d g = i.hom := by
  unfold inc conjugation
  rw [e, absolute_path]

@[simp] theorem inc_refl : inc d (.refl x) = .id _ :=
  inc_eq d _ (.id _) (by rw [id_path, Geom.sendPath_refl])

theorem inc_trans [CharZero y.Ω] [IsAlgClosure ℚ y.Ω] (g : EtPath x y) (h : EtPath y z) :
    inc d (g.trans h) = (inc d h).comp (inc d g) :=
  inc_eq d _ ((conjugation d h).comp (conjugation d g)) (by
    rw [comp_path, path_conjugation, path_conjugation, Geom.sendPath_trans])

theorem inc_trans_embedding (g : EtPath x y) (i : EtEmbedding y z) :
    inc d (g.trans i.path) = i.hom.comp (inc d g) :=
  inc_eq d _ ((i.push d).comp (conjugation d g)) (by
    rw [comp_path, path_conjugation, Geom.sendPath_trans, sendPath_path])

theorem inc_trSol [Algebra ℚ A] [Algebra.Etale ℚ A] [Module.Finite ℚ A] (g : EtPath x y)
    (s : Sol ((map d) x).rv A) (a : A) :
    ((map d).sendPath g).trSol s a = inc d g (s a) := by
  rw [← path_conjugation, path_trSol]; rfl

/-- Action on constants. -/
def gal : EtPath x x →* Gal(x.Ω/ℚ) :=
  (fundamental ((map d) x)).toMonoidHom.comp ((map d).sendLoop x)

theorem continuous_gal : Continuous (gal d (x := x)) :=
  (continuous_fundamental ((map d) x)).comp ((map d).continuous_sendLoop x)

theorem gal_apply (g : EtPath x x) (a : x.Ω) : gal d g a = inc d g a := by
  let y := (map d) x
  let g' := (map d).sendLoop x g
  have he := path_fundamental y g'
  exact DFunLike.congr_fun (inc_eq d g (ofGal y (fundamental y g')) he.symm).symm a

end EtSite

namespace EtRoot

variable [ConnectedSpace (PrimeSpectrum R)] {P : EtRoot R}
variable {x y z : (EtSite (Sp R)).pt}
variable {g : EtPath x y} {k : EtPath y z} {u : x.Ω} {v : y.Ω} {w : z.Ω}

theorem Moves.trans (h : P.Moves g u v) (h' : P.Moves k v w) : P.Moves (g.trans k) u w := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, e, rfl⟩ := h'
  obtain rfl : g.trSol s = t := (P.equiv _).injective (Subtype.ext e)
  exact ⟨s, rfl, by simp⟩

theorem Moves.symm (h : P.Moves g u v) : P.Moves g.symm v u := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨_, rfl, by simp⟩

theorem moves_embedding (i : EtEmbedding x y) (hu : u ^ P.n = x.rv P.t) :
    P.Moves i.path u (i.hom u) := by
  simpa [i.path_root] using P.moves_tr i.path ⟨u, hu⟩

theorem Moves.embedding (h : P.Moves g u v) (i : EtEmbedding y z) :
    P.Moves (g.trans i.path) u (i.hom v) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨_, rfl, by simp [i.path_trSol]⟩

variable [CharZero x.Ω] [IsAlgClosure ℚ x.Ω]

theorem moves_const (d : ℚ →+* R) (P : EtRoot ℚ)
    (hu : u ^ P.n = x.rv (d P.t)) :
    (P.base d).Moves g u (inc (Sp.map d) g u) := by
  obtain ⟨v', hv⟩ : ∃ v', (P.base d).Moves g u v' :=
    ⟨_, (P.base d).moves_tr g ⟨u, hu⟩⟩
  have : v' = inc (Sp.map d) g u := by
    obtain ⟨s, rfl, rfl⟩ := P.moves_base d g hv
    exact inc_trSol _ _ _ _
  exact this ▸ hv

theorem Moves.mul_root (d : ℚ →+* R) (h : P.Moves g u v) (a : x.Ω) (ha : a ^ P.n = 1) :
    P.Moves g (a * u) (inc (Sp.map d) g a * v) := by
  let Q : EtRoot ℚ := ⟨P.n, P.ne, 1, isUnit_one, by simp [P.ne]⟩
  exact (moves_const d Q (by simpa [Q])).mul h P rfl rfl
    (show d 1 * P.t = P.t by simp)

end EtRoot

namespace EtSite

section

variable [Algebra R S]
variable [ConnectedSpace (PrimeSpectrum R)] [ConnectedSpace (PrimeSpectrum S)]
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
variable {B : Type} [CommRing B] [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
variable [Algebra R B] [IsScalarTower R S B]
variable {x : (EtSite (Sp S)).pt}

open Algebra.TensorProduct TensorProduct

/-- Relative version of fullness. -/
theorem full_pull
    (f : Sol x.rv B → Sol (spMap (algebraMap R S) x).rv A)
    (h : ∀ g : EtPath x x, ∀ s,
      ((spMap (algebraMap R S)).sendPath g).trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s a, s (m a) = f s a := by
  obtain ⟨j, hj⟩ := full (fun s => (tensor R A x).symm (f s)) fun g s =>
    (tensor R A x).injective (by rw [← FPath.trSol_tensor,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, h])
  refine ⟨(j.restrictScalars R).comp includeRight, fun s a => ?_⟩
  change tensor R A x (s.comp j) a = f s a
  rw [hj, Equiv.apply_symm_apply]

end

variable {I : Type*} [Finite I]

private theorem separates [Algebra ℚ A] {f : ℚ →+* R} (e : I ≃ Sol f A) :
    ∃ a, Function.Injective (fun i => e i a) := by
  let := f.toAlgebra
  let g i : A →ₐ[ℚ] R := Sol.equivAlgHom (e i)
  let p := fun z : {z : I × I // z.1 ≠ z.2} =>
    ((g z.val.1).equalizer (g z.val.2)).toSubmodule
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p (fun z h =>
    z.property (e.injective (Sol.ext fun b =>
      show b ∈ p z from by rw [h]; exact Submodule.mem_top)))
  exact ⟨a, fun i j h => by_contra fun ne => ha ⟨(i, j), ne⟩ h⟩

open EtEmbedding

variable [ConnectedSpace (PrimeSpectrum R)] [Algebra ℚ R]
variable {x : (EtSite (Sp R)).pt} [CharZero x.Ω] [IsAlgClosure ℚ x.Ω]
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
variable [Algebra ℚ A] [IsScalarTower ℚ R A]


/-- Encode the elements of a finite Galois set by algebraic numbers, realizing
a label on the cover by an element integral over ℚ. -/
theorem separator
    (act : Gal(x.Ω/ℚ) →* Equiv.Perm I) (hc : IsLocallyConstant act)
    (label : Sol x.rv A → I)
    (h : ∀ g : EtPath x x, ∀ s,
      label (g.trSol s) = act (gal (Sp.map (algebraMap ℚ R)) g) (label s)) :
    ∃ η : I → x.Ω, Function.Injective η ∧ (∀ σ i, η (act σ i) = σ (η i)) ∧
      ∃ a : A, _root_.IsIntegral ℚ a ∧ ∀ s : Sol x.rv A, s a = η (label s) := by
  let z := spMap (algebraMap ℚ R) x
  let : CharZero z.Ω := inferInstanceAs (CharZero x.Ω)
  let : IsAlgClosure ℚ z.Ω := inferInstanceAs (IsAlgClosure ℚ x.Ω)
  obtain ⟨D, _, _, _, _, e, he⟩ := realize
    (act.comp (fundamental z).toMonoidHom)
    (hc.comp_continuous (continuous_fundamental z))
  have eq (g : EtPath z z) i : g.trSol (e i) = e (act (fundamental z g) i) := he g i
  obtain ⟨d, hd⟩ := separates e
  refine ⟨fun i => e i d, hd, fun σ i => ?_, ?_⟩
  · change e _ d = (ofGal z σ).hom _
    rw [← path_trSol, eq, fundamental_path]
  obtain ⟨m, hm⟩ := full_pull (fun s => e (label s)) fun g s => by rw [h]; exact he ..
  exact ⟨m d, (Algebra.IsIntegral.isIntegral d).map m, fun s => hm s d⟩

end EtSite

namespace OverPoint.Lift

section

variable {x y : (EtSite X).pt} {f : Y ⟶ X}

/-- Push a path upstairs between lifts, adjusting endpoints. -/
def pushPath (t : x.Lift f) (u : y.Lift f) (p : EtPath t.up u.up) : EtPath x y :=
  (FPath.cast t.push_up.symm).trans (((EtSite.map f).sendPath p).trans (.cast u.push_up))

@[simp] theorem pushPath_taut {z w : (EtSite Y).pt} (p : EtPath z w) :
    (z.taut f).pushPath (w.taut f) p = (EtSite.map f).sendPath p := by
  let q := (EtSite.map f).sendPath p
  change (FPath.refl _).trans (q.trans (.refl _)) = q
  simp

theorem tr_pushPath {M : (EtSite X).pt → Type*} {a : Sheets M} (ha : a.Lisse)
    (s : ∀ (x : X.GeomPt), x.Lift f → M x)
    (hs : ((EtSite.map f).pullSheets a).Global (fun z => s _ (z.taut f)))
    (t : x.Lift f) (u : y.Lift f) (p : EtPath t.up u.up) :
    (t.pushPath u p).tr ha (s x t) = s y u := by
  induction x, t using Lift.induction with | taut z =>
  induction y, u using Lift.induction with | taut w =>
  rw [pushPath_taut, Geom.sendPath_tr]
  exact p.tr_global _ hs

end

variable {x y z : (EtSite (Sp R)).pt} {σ : R →+* S}

def ofRing (f : S →+* x.Ω) (h : f.comp σ = x.rv) : x.Lift (Sp.map σ) :=
  ⟨Sp.map f, by rw [← Sp.map_comp, h, map_rv]⟩

@[simp]
theorem rv_ofRing (f : S →+* x.Ω) (h : f.comp σ = x.rv) :
    (ofRing f h).up.rv = f := Sp.pre_map f

theorem rv_comp (t : x.Lift (Sp.map σ)) : t.up.rv.comp σ = x.rv := by
  induction x, t using Lift.induction with
  | taut y => exact (y.rv_push σ).symm

variable [Algebra R A]

def ev (t : x.Lift (Sp.map σ)) (s : Sol σ A) : Sol x.rv A :=
  (s.map t.up.rv).ofEq t.rv_comp

@[simp]
theorem ev_apply (t : x.Lift (Sp.map σ)) (s : Sol σ A) (a : A) :
    t.ev s a = t.up.rv (s a) := rfl

theorem ev_taut (w : (EtSite (Sp S)).pt) (s : Sol σ A) :
    (w.taut (Sp.map σ)).ev s = EtSite.ev w s := rfl

variable [ConnectedSpace (PrimeSpectrum R)]

theorem moves_pushPath
    (t : y.Lift (Sp.map σ)) (u : z.Lift (Sp.map σ)) (p : EtPath t.up u.up)
    (P : EtRoot R) (a : S) (h : a ^ P.n = σ P.t) :
    P.Moves (t.pushPath u p) (t.up.rv a) (u.up.rv a) := by
  induction y, t using Lift.induction with | taut _ =>
  induction z, u using Lift.induction with | taut _ =>
  rw [pushPath_taut]
  exact P.moves_ev _ _ _ h

variable [CharZero x.Ω] [IsAlgClosure ℚ x.Ω]

/-- Preservation of a chosen root of unity. -/
theorem mu_pushPath (d : ℚ →+* R) (g : EtPath x y)
    (t : y.Lift (Sp.map σ)) (u : z.Lift (Sp.map σ)) (p : EtPath t.up u.up)
    (n : ℕ) [NeZero n] (a : S) (h : a ^ n = 1)
    (r : x.Ω) (e : inc (Sp.map d) g r = t.up.rv a) :
    inc (Sp.map d) (g.trans (t.pushPath u p)) r = u.up.rv a := by
  let P : EtRoot ℚ := ⟨n, NeZero.ne _, 1, isUnit_one, by simp [NeZero.ne]⟩
  have hr : r ^ P.n = x.rv (d P.t) := (inc (Sp.map d) g).injective (by
    rw [map_pow, e, ← map_pow]
    simp [P, h])
  apply (EtRoot.moves_const d P hr).unique
  have eg := EtRoot.moves_const d (g := g) P hr
  rw [e] at eg
  exact eg.trans (moves_pushPath t u p (P.base d) a
    (show a ^ n = σ (d 1) by rw [h, map_one, map_one]))

end OverPoint.Lift

namespace Site.FPath

variable {S : Site} {r s t u : S.pt}

@[simp] theorem trans_symm_assoc (p : S.FPath r s) (q : S.FPath r t) :
    p.trans (p.symm.trans q) = q := by rw [← trans_assoc, trans_symm, refl_trans]

@[simp] theorem symm_trans_assoc (p : S.FPath r s) (q : S.FPath s t) :
    p.symm.trans (p.trans q) = q := by rw [← trans_assoc, symm_trans, refl_trans]

theorem trans_right_injective (p : S.FPath r s) :
    Function.Injective (fun q : S.FPath t r => q.trans p) :=
  Function.LeftInverse.injective (g := fun q => q.trans p.symm) (fun _ => by simp [trans_assoc])

theorem trans_left_injective (p : S.FPath r s) :
    Function.Injective (fun q : S.FPath s t => p.trans q) :=
  Function.LeftInverse.injective (g := fun q => p.symm.trans q) (fun _ => by simp)

theorem trans_left_bijective (p : S.FPath r s) :
    Function.Bijective (fun q : S.FPath s t => p.trans q) :=
  ⟨trans_left_injective p, fun q => ⟨_, p.trans_symm_assoc q⟩⟩

theorem trans_right_bijective (p : S.FPath r s) :
    Function.Bijective (fun q : S.FPath t r => q.trans p) :=
  ⟨trans_right_injective p, fun q => ⟨q.trans p.symm, by simp [trans_assoc]⟩⟩

@[simp]
theorem cast_rfl : (FPath.cast rfl : S.FPath r r) = .refl r := rfl

end Site.FPath

end OAI.NumberTheory.Transcendence
