module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XBetti
public import OAI.NumberTheory.Transcendence.MixedTate.AV.MotiveCell
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lambda
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkPt
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath

/-!
# Relative Betti lattice

Write Λ for the lattice of logarithms of all combinations of rational
markers on a (connected) commutative algebraic group G. Combinations are
taken formally, so the markers need not be independent or even distinct.

A path p between markers determines an element λ(p) of Λ, via the
logarithmic increment. We show that Λ represents relative singular
H¹ (any coefficients), with this prescription on paths. In particular
this treats the markers as indexed points; we use mapping-fibre
cohomology, not cohomology relative to the subset in G(ℂ).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Betti SFT

/-- Indexing convention: the option type indexes the zero marker
and the given markers. Record the indexing function to allow easy
definitional compatibility. -/
structure Labels (ι : Type) [DecidableEq ι] where
  index : Option ι → (ι → ℤ)
  index_none : index none = 0
  index_some (i : ι) : index (some i) = Pi.single i 1

namespace Labels
attribute [simp] index_none index_some

variable {k : Type} [CommRing k] {G : AGp (Sp k)}
variable {ι : Type} [DecidableEq ι]
variable (L : Labels ι) (j : (ι → ℤ) →+ G.ratPt) (s : (Sp k).pt ℂ)

/-- Markers for Λ (`M.markers` for 1-motives). -/
def markers (a : Option ι) : base (Sp k) ⟶ G.alg :=
  G.asSection (j (L.index a))

variable [Finite ι]

abbrev Points (ι : Type) [Finite ι] (s : (Sp k).pt ℂ) := (markObj (Sp k) (Option ι)).pt s

def vec (a : Points ι s) : ι → ℤ :=
  L.index ((markPt s _).symm a)

@[simp] lemma vec_markPt (a : Option ι) :
    L.vec s (markPt s _ a) = L.index a := by simp [vec]

/-- Analytic marking map. -/
def an : C(Points ι s, G.pt s) :=
  ⟨G.run (markMap (L.markers j)), continuous_run _ _⟩

lemma an_apply (a) : L.an j s a = G.ratMap s (j (L.vec s a)) := by
  obtain ⟨a,rfl⟩ := (markPt s _).surjective a
  apply (G.rawEquiv s).injective
  simp [an, raw_run, markers, asSection_pt]

variable {A : Type} [AddCommGroup A]

lemma existsLinear (d : Points ι s → A) :
    ∃ g : (ι → ℤ) →ₗ[ℤ] A, ∀ a b, g (L.vec s b - L.vec s a) = d b - d a := by
  let e := markPt s (Option ι)
  let g := (Pi.basisFun ℤ ι).constr ℤ (fun i => d (e (some i)) - d (e none))
  have hg (a) : g (L.vec s a) = d a - d (e none) := by
    obtain ⟨a,rfl⟩ := e.surjective a
    rw [vec_markPt]
    cases a with
    | none => simp
    | some i =>
      rw [index_some, ← Pi.basisFun_apply]
      exact Module.Basis.constr_basis ..
  exact ⟨g, fun a b => by rw [map_sub, hg, hg, sub_sub_sub_cancel_right]⟩

variable [ExpTheory]
variable {a b c : Points ι s}

/-- Element of Λ given by a path between markers. -/
def lam (p : Path (L.an j s a) (L.an j s b)) : G.Lambda j s where
  log := pathLog p
  u := L.vec s b - L.vec s a
  exp_log := by rw [exp_pathLog, an_apply, an_apply, map_sub, map_sub]

@[simp] lemma log_lam (p : Path (L.an j s a) (L.an j s b)) :
    (L.lam j s p).log = pathLog p := rfl

@[simp] lemma u_lam (p : Path (L.an j s a) (L.an j s b)) :
    (L.lam j s p).u = L.vec s b - L.vec s a := rfl

@[simp] lemma lam_trans (p : Path (L.an j s a) (L.an j s b))
    (q : Path (L.an j s b) (L.an j s c)) :
    L.lam j s (p.trans q) = L.lam j s p + L.lam j s q := by
  apply Lambda.ext
  · simp
  · simp only [u_lam, Lambda.u_add]; abel

@[simp] lemma lam_symm (p : Path (L.an j s a) (L.an j s b)) :
    L.lam j s p.symm = -L.lam j s p := by
  apply Lambda.ext <;> simp

lemma lam_loop (p : Path (L.an j s a) (L.an j s a)) :
    L.lam j s p = Lambda.incl G j s (loopLog p) :=
  Lambda.ext rfl (sub_self _)

lemma exists_lam_loop (a : Points ι s) (v : G.lattice s) :
    ∃ p : Path (L.an j s a) (L.an j s a), L.lam j s p = Lambda.incl G j s v := by
  refine ⟨straight _ _ v ((mem_lattice.mp v.property).trans (sub_self _).symm), ?_⟩
  apply Lambda.ext <;> simp

variable [PreconnectedSpace (G.pt s)]

@[elab_as_elim] lemma induction (x : G.Lambda j s) (motive : G.Lambda j s → Prop)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (path : ∀ {a b} (p : Path (L.an j s a) (L.an j s b)), motive (L.lam j s p)) :
    motive x := by
  have := pathConnected_pt G s
  let a := markPt s (Option ι) none
  have hi (v) : motive (Lambda.incl G j s v) := by
    obtain ⟨p,h⟩ := L.exists_lam_loop j s a v
    exact h ▸ path p
  have hz : motive 0 := by simpa using hi 0
  have hn (y) (hy : motive y) (n : ℕ) : motive (n • y) := by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [succ_nsmul]; exact add _ _ ih hy
  let b (i : ι) := markPt s (Option ι) (some i)
  let p (i : ι) := PathConnectedSpace.somePath (L.an j s a) (L.an j s (b i))
  have hp (i) (n : ℤ) : motive (n • (L.lam j s (p i))) := by
    cases n with
    | ofNat n => simpa using hn _ (path (p i)) n
    | negSucc n =>
      simpa using hn _ (path (p i).symm) (n + 1)
  let := Fintype.ofFinite ι
  let B := Pi.basisFun ℤ ι
  let y := ∑ i, (B.repr x.u) i • L.lam j s (p i)
  have hy : motive y := Finset.sum_induction _ motive add hz (fun _ _ => hp ..)
  have eu : y.u = x.u := by simpa [y, a, b, B] using B.sum_repr x.u
  obtain ⟨v,hv⟩ := (Lambda.exact_incl_uLinear G j s (x-y)).mp (by simp [eu])
  exact sub_add_cancel x y ▸ add _ _ (hv ▸ hi v) hy

lemma lam_ext {f g : G.Lambda j s →ₗ[ℤ] A}
    (h : ∀ {a b} (p : Path (L.an j s a) (L.an j s b)), f (L.lam j s p) = g (L.lam j s p)) :
    f = g :=
  LinearMap.ext fun x => L.induction j s x _
    (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂]) h

/-! ### Identification -/

open Cx.fiber

private lemma discrepancy (r : relCohom A (L.an j s) 1) (f : G.Lambda j s →ₗ[ℤ] A)
    (h : ∀ v, f (Lambda.incl G j s v) =
      G.hBetti s ((π (pull A (L.an j s))).H 1 r) v) :
    ∃ d : Points ι s → A, ∀ {a b} (p : Path (L.an j s a) (L.an j s b)),
      relValue _ p r - f (L.lam j s p) = d b - d a := by
  have := pathConnected_pt G s
  let o := markPt s (Option ι) none
  let q (a) := PathConnectedSpace.somePath (L.an j s o) (L.an j s a)
  refine ⟨fun a => relValue _ (q a) r - f (L.lam j s (q a)), ?_⟩
  intro a b p
  let l := ((q a).trans p).trans (q b).symm
  have e : relValue _ l r = f (L.lam j s l) := by
    rw [lam_loop, h, hBetti_loopLog, relValue_loop]
  simp only [l, relValue_trans, relValue_symm, lam_trans, lam_symm, map_add, map_neg] at e
  dsimp only
  linear_combination (norm := abel) e

lemma exists_lam_hom (r : relCohom A (L.an j s) 1) :
    ∃ f : G.Lambda j s →ₗ[ℤ] A, ∀ {a b} (p : Path (L.an j s a) (L.an j s b)),
      f (L.lam j s p) = relValue _ p r := by
  obtain ⟨e,he,-⟩ := Lambda.exists_split G j s (surjective_exp G s)
  let f := (G.hBetti s ((π (pull A (L.an j s))).H 1 r)).comp
    ((LinearMap.fst _ _ _).comp e.toLinearMap)
  obtain ⟨d,hd⟩ := L.discrepancy j s r f (by simp [f, he])
  obtain ⟨g,hg⟩ := L.existsLinear s d
  refine ⟨f + g.comp (Lambda.uLinear G j s), ?_⟩
  intro a b p
  change f (L.lam j s p) + g (L.vec s b - L.vec s a) = _
  rw [hg, ← hd p, add_sub_cancel]

lemma exists_lam_class (f : G.Lambda j s →ₗ[ℤ] A) :
    ∃ r : relCohom A (L.an j s) 1, ∀ {a b} (p : Path (L.an j s a) (L.an j s b)),
      relValue _ p r = f (L.lam j s p) := by
  let abs := (G.hBetti s).symm (f.comp (Lambda.incl G j s))
  have hp : (pull A (L.an j s)).H 1 abs = 0 := by
    refine loopValue_ext fun x p => ?_
    have : p = .refl x := Path.ext <| funext fun t =>
      (PreconnectedSpace.constant inferInstance p.continuous).trans p.source
    rw [this, loopValue_refl, loopValue_refl]
  obtain ⟨r,hr⟩ := ((les (pull A (L.an j s))).mid 1 abs).mp hp
  obtain ⟨d,hd⟩ := L.discrepancy j s r f (by rw [hr]; simp [abs])
  obtain ⟨D,hD⟩ := exists_value d (by
    rintro a b ⟨p⟩
    exact congrArg d (p.source.symm.trans
      ((PreconnectedSpace.constant inferInstance p.continuous).trans p.target)))
  refine ⟨r - δ (pull A (L.an j s)) (by decide) D, ?_⟩
  intro a b p
  rw [map_sub, relValue_δ, hD, hD, ← hd p, sub_sub_cancel]

lemma rel_ext {r r' : relCohom A (L.an j s) 1}
    (h : ∀ {a b} (p : Path (L.an j s a) (L.an j s b)),
      relValue _ p r = relValue _ p r') : r = r' :=
  have := pathConnected_pt G s
  relValue_ext_based (x := markPt s (Option ι) none) (L.an j s) (fun _ => h)

/-- Evaluate relative classes on Λ. -/
def hRel : relCohom A (L.an j s) 1 ≃+ (G.Lambda j s →ₗ[ℤ] A) where
  toFun r := (L.exists_lam_hom j s r).choose
  invFun f := (L.exists_lam_class j s f).choose
  left_inv _ := L.rel_ext j s (fun p =>
    ((L.exists_lam_class j s _).choose_spec p).trans ((L.exists_lam_hom j s _).choose_spec p))
  right_inv _ := L.lam_ext j s (fun p =>
    ((L.exists_lam_hom j s _).choose_spec p).trans ((L.exists_lam_class j s _).choose_spec p))
  map_add' r r' := L.lam_ext j s (fun p => by
    rw [LinearMap.add_apply, (L.exists_lam_hom j s (r+r')).choose_spec p,
      (L.exists_lam_hom j s r).choose_spec p, (L.exists_lam_hom j s r').choose_spec p, map_add])

lemma hRel_lam (r : relCohom A (L.an j s) 1) (p : Path (L.an j s a) (L.an j s b)) :
    L.hRel j s r (L.lam j s p) = relValue _ p r :=
  (L.exists_lam_hom j s r).choose_spec p

lemma relValue_hRel_symm (f : G.Lambda j s →ₗ[ℤ] A) (p : Path (L.an j s a) (L.an j s b)) :
    relValue _ p ((L.hRel j s).symm f) = f (L.lam j s p) :=
  (L.exists_lam_class j s f).choose_spec p

lemma hRel_smul {R : Type} [Ring R] [Module R A] (d : R) (r : relCohom A (L.an j s) 1) :
    L.hRel j s (d • r) = d • L.hRel j s r := by
  apply L.lam_ext j s
  intros
  rw [LinearMap.smul_apply, hRel_lam, hRel_lam, relValue_smul]

lemma hRel_post {B : Type} [AddCommGroup B] (f : A →+ B)
    (r : relCohom A (L.an j s) 1) (x : G.Lambda j s) :
    L.hRel j s ((relPost _ f).H 1 r) x = f (L.hRel j s r x) := by
  induction x using L.induction j s with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | path p => rw [hRel_lam, hRel_lam, relValue_post]

lemma hRel_incl (r : relCohom A (L.an j s) 1) (v : G.lattice s) :
    L.hRel j s r (Lambda.incl G j s v) =
      G.hBetti s ((π (pull A (L.an j s))).H 1 r) v := by
  obtain ⟨p,h⟩ := L.exists_lam_loop j s (markPt s (Option ι) none) v
  have hv := Lambda.incl_injective G j s ((L.lam_loop j s p).symm.trans h)
  rw [← h, hRel_lam, relValue_loop, ← hv, hBetti_loopLog]

end Labels

end OAI.NumberTheory.Transcendence.AGp
