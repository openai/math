module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.FTFinitude
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Finiteness from silent paths

For a representation on a smooth affine, suppose the image after passing
to a finite étale cover is pro-ℓ (we require a weaker operational form of
this condition). Then the characteristic polynomials at points fixed by
a chosen lift of Frobenius take finitely many values, for good primes.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.FT

open Site OverPoint

variable {X Y : Scheme.{0}}
  {K : Type} [Field K] [IsAlgClosed K] {τ : K →+* K}

namespace Fix

def push (f : X ⟶ Y) (x : Fix X τ) : Fix Y τ :=
  ⟨x.val ≫ f, by rw [← Category.assoc, x.property]⟩

def power (x : Fix X τ) (n : ℕ) : Fix X (τ ^ n) :=
  ⟨x.val, by
    induction n with
    | zero => rw [pow_zero, RingHom.one_def, Sp.map_id, Category.id_comp]
    | succ n ih => rw [pow_succ, RingHom.mul_def, Sp.map_comp, Category.assoc, x.property, ih]⟩

abbrev point (x : Fix X τ) : X.GeomPt := .of x.val
def iso (x : Fix X τ) : EtEmbedding x.point x.point := ⟨τ, x.property⟩

end Fix

/-- A groupoid representation, using a common model for all fibers. -/
structure Mon (X : Scheme.{0}) (G : Type*) [Group G] where
  tr {x y : X.GeomPt} : EtPath x y → G
  trans {x y z} (g : EtPath x y) (h : EtPath y z) :
    tr (g.trans h) = tr h * tr g

namespace Mon
variable {G : Type*} [Group G] (r : Mon X G)

lemma refl (x) : r.tr (.refl x) = 1 := by
  simpa using (r.trans (.refl x) (.refl x)).symm

def pull (f : Y ⟶ X) : Mon Y G where
  tr p := r.tr ((EtSite.map f).sendPath p)
  trans g h := by rw [Geom.sendPath_trans, r.trans]

def value (x : Fix X τ) := r.tr x.iso.path

lemma value_push (f : Y ⟶ X) (y : Fix Y τ) :
    r.value (y.push f) = (r.pull f).value y :=
  congrArg r.tr (y.iso.sendPath_path f).symm

lemma value_of_embed (x : Fix X τ) (a b : Sp K ⟶ X)
    (e : EtEmbedding (Scheme.GeomPt.of a) (.of b))
    (he : e.hom = τ) (ha : a = x.val) (hb : b = x.val) :
    r.tr e.path = r.value x := by
  subst a b
  rw [show e = x.iso from EtEmbedding.ext he]; rfl

lemma tr_embed_power {x : X.GeomPt} (e : EtEmbedding x x) (n : ℕ) :
    ∃ d : EtEmbedding x x, d.hom = e.hom ^ n ∧ r.tr d.path = r.tr e.path ^ n := by
  induction n with
  | zero => exact ⟨.id _, (pow_zero e.hom).symm, by rw [EtEmbedding.id_path, refl, pow_zero]⟩
  | succ n ih =>
    obtain ⟨d, hd, h⟩ := ih
    exact ⟨d.comp e, by rw [pow_succ, ← hd]; rfl, by rw [EtEmbedding.comp_path, trans, h, pow_succ]⟩

omit [IsAlgClosed K] in
lemma power_val (x : Fix X τ) (n : ℕ) : (x.power n).val = x.val := by
  rcases x with ⟨a,h⟩
  change _ = a
  rfl

lemma value_power (x : Fix X τ) (n : ℕ) : r.value (x.power n) = r.value x ^ n := by
  obtain ⟨d, hd, h⟩ := r.tr_embed_power x.iso n
  have hval := (power_val x n).symm
  exact (value_of_embed r _ x.val x.val d hd hval hval).symm.trans h

lemma pull_value_embed (f : Y ⟶ X) (g : Y ⟶ Y) (w : g ≫ f = f)
    (x : Fix X τ) (a : Sp K ⟶ Y) (ha : a ≫ f = x.val)
    (e : EtEmbedding (Scheme.GeomPt.of a) (.of (a ≫ g))) (he : e.hom = τ) :
    (r.pull f).tr e.path = r.value x := by
  change r.tr ((EtSite.map f).sendPath _) = _
  rw [EtEmbedding.sendPath_path]
  exact r.value_of_embed x _ _ (e.push f) he ha
    ((Category.assoc a g f).trans (by rw [w,ha]))

lemma pull_invariant (f : Y ⟶ X) (g : Y ⟶ Y) (w : g ≫ f = f)
    {a b : Y.GeomPt} (p : EtPath a b) :
    (r.pull f).tr ((EtSite.map g).sendPath p) = (r.pull f).tr p := by
  change r.tr ((EtSite.map f).sendPath _) = r.tr _
  rw [← Geom.sendPath_comp]
  suffices (EtSite.map f).comp (EtSite.map g) = EtSite.map f from
    congrArg (fun F ↦ r.tr (Geom.sendPath F p)) this
  rw [← EtSite.map_comp,w]

lemma eq_any [PreconnectedSpace X] (x : X.GeomPt)
    (h : ∀ p : EtPath x x, r.tr p = 1)
    {a b : X.GeomPt} (p q : EtPath a b) : r.tr p = r.tr q := by
  obtain ⟨s⟩ := FPath.nonempty (EtSite.preconnected X) x a
  obtain ⟨t⟩ := FPath.nonempty (EtSite.preconnected X) b x
  simpa only [trans,mul_right_inj,mul_left_inj] using
    (h ((s.trans p).trans t)).trans (h ((s.trans q).trans t)).symm

/-- If paths coming from each silent test are path independent, class functions are stable. -/
lemma stable (ℓ : ℕ)
    (hr : ∀ (T : Scheme.{0}) [PreconnectedSpace T] (_ : Silent T ℓ) (f : T ⟶ X),
      ∃ x : T.GeomPt, ∀ p : EtPath x x, (r.pull f).tr p = 1)
    {α : Type} (c : G → α) (hc : ∀ u v, c (v * u * v⁻¹) = c u) :
    Stable ℓ (fun x : Fix X τ ↦ c (r.value x)) := by
  intro x y T hT hs f g w a b ha hb ha' hb'
  obtain ⟨p⟩ := FPath.nonempty (EtSite.preconnected T) (Scheme.GeomPt.of a) (Scheme.GeomPt.of b)
  obtain ⟨z,hz⟩ := hr T hs f
  let A : EtEmbedding (.of a) (.of (a ≫ g)) := ⟨τ, ha'⟩
  let B : EtEmbedding (.of b) (.of (b ≫ g)) := ⟨τ, hb'⟩
  have e := (r.pull f).eq_any z hz (p.trans B.path) (A.path.trans ((EtSite.map g).sendPath p))
  rw [trans, trans, pull_invariant r f g w,
    r.pull_value_embed f g w x a ha A rfl,
    r.pull_value_embed f g w y b hb B rfl] at e
  dsimp only
  rw [eq_mul_inv_of_mul_eq e, hc]

def loop (x : X.GeomPt) : EtPath x x →* G where
  toFun := r.tr
  map_mul' p q := r.trans q p
  map_one' := r.refl x

def based {x y : X.GeomPt} (p : EtPath x y) :
    EtPath y y →* EtPath x x where
  toFun g := (p.trans g).trans p.symm
  map_one' := by simp [FPath.one_def]
  map_mul' g h := by
    simp only [FPath.mul_def, FPath.trans_assoc]
    rw [← FPath.trans_assoc p.symm, FPath.symm_trans, FPath.refl_trans]

lemma continuous_based {x y : X.GeomPt} (p : EtPath x y) :
    Continuous (based p) := FPath.continuous_trans.comp
      ((FPath.continuous_trans.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)

lemma based_one {x y : X.GeomPt} (p : EtPath x y) (g : EtPath y y)
    (h : r.loop x (based p g) = 1) : r.tr g = 1 := by
  change r.tr ((p.trans g).trans p.symm) = 1 at h
  have e := h.trans (r.refl x).symm
  rw [← p.trans_symm, trans, trans, trans, mul_right_inj] at e
  simpa using e

def QuietAt {T : Scheme.{0}} (x : T.GeomPt) (ℓ : ℕ) : Prop :=
  ∀ f : EtPath x x → ZMod ℓ, IsLocallyConstant f →
    (∀ g h, f (g.trans h) = f g + f h) → ∀ g, f g = 0

/-- On a finite-index open subgroup of the fundamental group,
the representation is trivial on images from silent groups. -/
def Controlled {x : X.GeomPt} (ρ : EtPath x x →* G) (ℓ : ℕ) : Prop :=
  ∃ (I : Type 1) (_ : Group I) (_ : Finite I) (d : EtPath x x →* I),
    IsLocallyConstant d ∧
    ∀ (T : Scheme.{0}) (z : T.GeomPt), QuietAt z ℓ →
    ∀ u : EtPath z z →* EtPath x x, Continuous u →
      (∀ g, d (u g) = 1) → ∀ g, ρ (u g) = 1

open Function

lemma periodic {I : Type*} [Finite I] (s : I) (f : I → I) :
    ∃ i, f^[(Nat.card I).factorial] i = i := by
  cases nonempty_fintype I
  obtain ⟨a,b,lt,e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (fun n ↦ Set.mem_univ (f^[n] s)) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card]
  refine ⟨_, Function.isPeriodicPt_factorial_card_of_mem_periodicPts
    (x := f^[a] s) ⟨b-a, by omega, ?_⟩⟩
  rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel lt.le, ← e]

lemma power_lift (f : Y ⟶ X) (x : Fix X τ) {I : Type*} [Finite I] [Nonempty I]
    (e : x.point.Lift f ≃ I) :
    ∃ y : Fix Y (τ^(Nat.card I).factorial), y.push f = x.power (Nat.card I).factorial := by
  have := Finite.of_equiv _ e.symm
  let h (a : x.point.Lift f) : x.point.Lift f :=
    ⟨Sp.map τ ≫ a.hom, by rw [Category.assoc, a.fac]; exact x.property⟩
  obtain ⟨a,ha⟩ := periodic (e.symm (Classical.ofNonempty)) h
  rw [Nat.card_congr e] at ha
  have eq (n : ℕ) : Sp.map (τ^n) ≫ a.hom = (h^[n] a).hom := by
    induction n with
    | zero => rw [pow_zero, RingHom.one_def, Sp.map_id, Category.id_comp]; rfl
    | succ n ih =>
      rw [pow_succ', RingHom.mul_def, Sp.map_comp, Category.assoc, ih, iterate_succ_apply']
  exact ⟨⟨a.hom, by rw [eq, ha]⟩, Subtype.ext (a.fac.trans (power_val x _).symm)⟩

open Arith.Local

lemma eventual_power {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    [Finitude] (π : Sp R ⟶ Sp ℚ) [Smooth π]
    (r : Mon (Sp R) G) (ℓ : Nat.Primes)
    {x : (Sp R).GeomPt} (hc : Controlled (r.loop x) ℓ)
    {α : Type} (c : G → α) (conj : ∀ u v, c (v * u * v⁻¹) = c u) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ (g : GQp p) (q : ℕ), 1 < q → IsGeoFrob g q →
      ∃ n : ℕ, 0 < n ∧ (Set.range fun y : Fix (Sp R) (act g) => c (r.value y ^ n)).Finite := by
  obtain ⟨I, _, _, d, hd, quiet⟩ := hc
  obtain ⟨B, _, _, _, _, e, he⟩ := EtSite.realize
    ((MulAction.toPermHom I I).comp d) (hd.comp (MulAction.toPermHom I I))
  let f := Sp.map (algebraMap R B)
  let r' := r.pull f
  have : Etale f := EtSite.sp_etale
  let n := (Nat.card I).factorial
  have pos : 0 < n := Nat.factorial_pos _
  filter_upwards [Finitude.finite _ (f ≫ π) ℓ] with p hp g q hq hg
  refine ⟨n, pos, ?_⟩
  specialize hp (g^n) (q^n) (one_lt_pow₀ hq pos.ne') (hg.pow n)
  rw [act_pow] at hp
  apply (hp α _ (r'.stable ℓ ?_ c conj)).subset
  · rintro _ ⟨y,rfl⟩
    obtain ⟨P⟩ := EtSite.path_nonempty y.point x
    obtain ⟨z,hz⟩ := power_lift f y
      (y.point.liftSol.trans (P.trSol.trans e.symm))
    exact ⟨z, congrArg c (by rw [← value_power, ← hz, value_push])⟩
  intro T hT hs j
  obtain ⟨z,hz⟩ := hs
  let y := (z.push j).push f
  obtain ⟨P⟩ := EtSite.path_nonempty x y
  let jπ := (EtSite.map j).sendLoop z
  let fπ := (EtSite.map f).sendLoop (z.push j)
  let map := (based P).comp (fπ.comp jπ)
  have cont : Continuous map := (continuous_based P).comp
    ((Geom.continuous_sendLoop ..).comp (Geom.continuous_sendLoop ..))
  suffices kernel : ∀ u, d (map u) = 1 from
    ⟨z, fun u ↦ r.based_one P (fπ (jπ u)) (quiet T z hz map cont kernel u)⟩
  intro u
  -- Any lifted loop fixes a solution. The parameter action is free.
  obtain ⟨i, hi⟩ := (e.trans P.trSol).surjective
    (EtSite.ev (z.push j) (EtSite.self R B))
  change P.trSol (e i) = _ at hi
  have fixed : (fπ (jπ u)).trSol (P.trSol (e i)) = P.trSol (e i) := by
    rw [hi]
    exact FPath.trSol_ev _ _
  suffices d (map u) * i = 1 * i from mul_right_cancel this
  rw [one_mul]
  apply e.injective
  refine (he (map u) i).symm.trans ?_
  change ((P.trans (fπ (jπ u))).trans P.symm).trSol (e i) = _
  simp [FPath.trSol_trans,fixed]

open Polynomial
variable {L : Type} [Field L]

local notation "z" => Polynomial.X

lemma cp_div_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L) (n : ℕ) :
    M.charpoly ∣ (M ^ n).charpoly.comp (z ^ n) := by
  let φ := compRingHom (z ^ n : Polynomial L)
  have e (N : Matrix ι ι L) :
      φ.mapMatrix N.charmatrix = Matrix.scalar ι z ^ n - C.mapMatrix N := by
    rw [← map_pow]
    ext i j : 1
    simp [Matrix.charmatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, φ]
    split <;> simp
  change M.charmatrix.det ∣ φ (M ^ n).charmatrix.det
  rw [RingHom.map_det, e, map_pow]
  obtain ⟨N,h⟩ := (Matrix.scalar_commute z (Commute.all _) (C.mapMatrix M)).sub_dvd_pow_sub_pow n
  rw [h, Matrix.det_mul]
  exact dvd_mul_right _ _

variable {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]

def cp (f : V ≃ₗ[L] V) := f.toLinearMap.charpoly

lemma cp_div (f : V ≃ₗ[L] V) (n : ℕ) :
    cp f ∣ (cp (f ^ n)).comp (z ^ n) := by
  let b := Module.finBasis L V
  have : (f^n).toLinearMap = f.toLinearMap ^ n := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ,pow_succ,← ih]; rfl
  rw [cp, cp, this, ← LinearMap.charpoly_toMatrix _ b,
    ← LinearMap.charpoly_toMatrix (_ ^ n) b, ← LinearMap.toMatrix_pow]
  exact cp_div_aux _ _

/-- Finite characteristic polynomials at points fixed by a lift of Frobenius. -/
lemma finite {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    [Finitude] (π : Sp R ⟶ Sp ℚ) [Smooth π]
    (r : Mon (Sp R) (V ≃ₗ[L] V)) (ℓ : Nat.Primes)
    {x : (Sp R).GeomPt} (hc : Controlled (r.loop x) ℓ) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ (g : GQp p) (q : ℕ), 1 < q → IsGeoFrob g q →
      (Set.range fun y : Fix (Sp R) (act g) => cp (r.value y)).Finite := by
  filter_upwards [r.eventual_power π ℓ hc cp (fun u v => v.charpoly_conj _)] with p hp g q hq hg
  obtain ⟨n,hn,h⟩ := hp g q hq hg
  let D (P : Polynomial L) := {Q : Polynomial L | Q.Monic ∧ Q ∣ P.comp (z^n)}
  apply (h.biUnion (t := D) ?_).subset
  · rintro _ ⟨y,rfl⟩
    exact Set.mem_biUnion (Set.mem_range_self y)
      ⟨LinearMap.charpoly_monic _, cp_div _ _⟩
  rintro _ ⟨y, rfl⟩
  apply Set.finite_coe_iff.mp
  exact @Finite.of_fintype _ (fintypeSubtypeMonicDvd _
    (((LinearMap.charpoly_monic _).comp (monic_X_pow n) (by simpa using hn.ne')).ne_zero))

end Mon

end OAI.NumberTheory.Transcendence.MumfordTate.H.FT
