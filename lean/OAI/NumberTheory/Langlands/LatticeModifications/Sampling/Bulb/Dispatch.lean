module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Vessel
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Bin.Mask

/-!
# The relay, including special factors

On the cut base, color a generic point of the monic cover selected
if its image is hit from a selected point. Over D(d), injectivity
on points over these generics ensures the coloring pulls back to
precisely our original one. Realize the coloring by a factorization
and send the data to the sampler.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall Bin Envelope Function

variable {G : Ground} {σ ρ : Type} {D : Raw G σ ρ} {M : Root D}

namespace Vessel
variable (V : Vessel M)

/-- Special monic. -/
def φ := tr face V.χ

lemma φ_mon : V.φ.Monic := V.mon.map _

def faceBox : box V.χ ⟶ box V.φ := changeBox face _

lemma into_face : into V.χ ≫ V.faceBox = face ≫ into _ := into_changeBox ..

/-- Generic points on the special cover. -/
def Generic (y : PrimeSpectrum (box V.φ)) : Prop :=
  primeMap (into V.φ) y = ⊥

def palette : Set (PrimeSpectrum (box V.φ)) :=
  {y | ∃ x ∈ D.sel, primeMap V.θ (ptSpec _ x) = primeMap V.faceBox y}

lemma match_palette {x : (Spec D.R).Pt} {y : PrimeSpectrum (box V.φ)}
    (eq : primeMap V.θ (ptSpec _ x) = primeMap V.faceBox y)
    (av : V.d ∉ (primeMap V.θ (ptSpec _ x)).asIdeal)
    (gen : V.Generic y) :
    y ∈ V.palette ↔ x ∈ D.sel := by
  refine ⟨?_, fun m => ⟨x, m, eq⟩⟩
  rintro ⟨x', m, e⟩
  suffices x = x' by rwa [this]
  refine (ptSpec _).injective (V.inj (eq.trans e.symm) av ?_)
  rw [eq, ← primeMap_comp, V.into_face, primeMap_comp, gen]
  exact Set.mem_insert_of_mem _ rfl

structure Split where
  f : Polynomial (P G.k (J σ ρ))
  g : Polynomial (P G.k (J σ ρ))
  mf : f.Monic
  mg : g.Monic
  prod : f * g = V.φ
  mask (y : PrimeSpectrum (box V.φ)) : V.Generic y →
    (form V.φ f ∈ y.asIdeal ↔ y ∈ V.palette) ∧
    (form V.φ g ∈ y.asIdeal ↔ y ∉ V.palette)

lemma splits : Nonempty V.Split := by
  obtain ⟨f, g, mf, mg, prod, mask⟩ := Bin.mask V.φ_mon V.palette
  exact ⟨⟨f, g, mf, mg, prod, fun y gen =>
    mask y (congrArg PrimeSpectrum.asIdeal gen)⟩⟩

/-- Split data defines the sampler relay. -/
def Split.dispatch {V : Vessel M} (S : V.Split) : Relay D where
  e := M.e
  t := M.path.hom (var none)
  w i := M.path.hom (var (some (.inl i)))
  z i := M.send.hom (M.v i)
  h := V.θ.hom (seed V.χ)
  χ := V.χ
  F := tr back S.f
  Fc := tr back S.g
  Δ := V.Δ
  numer := V.numer

open IsLocalRing

private lemma near_dot {T : G.Alg} (F : box V.χ ⟶ T) (p : PrimeSpectrum T)
    (deep : ∀ i, (into V.χ ≫ F).hom (var i) ∈ p.asIdeal)
    (small : F.hom (seed V.χ) ∈ p.asIdeal) :
    primeMap F p = kernel V.dot.hom.toRingHom := by
  let Q := CommAlgCat.of G.k (T ⧸ p.asIdeal)
  let c : baseAlg G.k ⟶ Q := Envelope.base _ _
  let r : T ⟶ Q := CommAlgCat.ofHom (Ideal.Quotient.mkₐ _ _)
  have e : F ≫ r = V.dot ≫ c := by
    refine Bin.ext ?_ ?_
    · rw [← Category.assoc, ← Category.assoc, V.into_dot]
      refine poly_ext fun i => ?_
      change r.hom ((into V.χ ≫ F).hom _) = c.hom (origin.hom _)
      rw [origin_var, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (deep i)
    · change r.hom (F.hom _) = c.hom (V.dot.hom _)
      rw [V.dot_seed, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr small
  refine PrimeSpectrum.ext (Ideal.ext (fun b => ?_))
  calc
    _ ↔ (F ≫ r).hom b = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
    _ ↔ V.dot.hom b = 0 := by
      rw [e]; exact map_eq_zero (algebraMap G.k (T ⧸ p.asIdeal))

private lemma prolong {T : G.Alg} [IsDomain T] [IsIntegrallyClosed T]
    [IsLocalRing T] [PerfectRing T G.p]
    (v : P G.k (I σ ρ) ⟶ T) (deep : ∀ i, v.hom (var i) ∈ maximalIdeal T)
    (ne : v.hom V.Δ ≠ 0) (h : T) (small : h ∈ maximalIdeal T)
    (root : (tr v V.χ).IsRoot h) :
    ∃! y : D.R →ₐ[G.k] T, D.Closes y ∧ y.comp M.path.hom = v.hom ∧
      y (V.θ.hom (seed V.χ)) = h := by
  let F := unpack v h ((eval_tr _ _ _).symm.trans root)
  have base : into V.χ ≫ F = v := into_unpack ..
  have seed_eq : F.hom (seed V.χ) = h := unpack_seed ..
  let p : PrimeSpectrum T := ⟨maximalIdeal T, inferInstance⟩
  have eq : primeMap F p = kernel V.dot.hom.toRingHom :=
    V.near_dot F p (base.symm ▸ deep) (by rw [seed_eq]; exact small)
  have unit : IsUnit (F.hom V.d) :=
    notMem_maximalIdeal.mp (show V.d ∉ (primeMap F p).asIdeal by rw [eq]; exact V.avoid)
  obtain ⟨y, hy, uniq⟩ := V.ascend F unit (by rw [base]; exact ne)
  refine ⟨y.hom, ⟨?_, ?_, (congrArg (·.hom (seed V.χ)) hy).trans seed_eq⟩, ?_⟩
  · have near : primeMap y p = kernel D.x.toRingHom :=
      V.unique_prime (by rw [← primeMap_comp, hy, eq])
    exact fun r hr => show r ∈ (primeMap y p).asIdeal by rw [near]; exact hr
  · have : M.path ≫ y = v := by rw [← V.into_θ, Category.assoc, hy, base]
    exact congrArg CommAlgCat.Hom.hom this
  · rintro z ⟨-, e, w⟩
    refine congrArg CommAlgCat.Hom.hom (uniq (CommAlgCat.ofHom z)
      (Bin.ext ?_ (w.trans seed_eq.symm)))
    rw [← Category.assoc, V.into_θ, base]
    exact CommAlgCat.hom_ext e

private lemma avoid_near {x : (Spec D.R).Pt} (near : x ⤳ bpt D.site) :
    V.d ∉ (primeMap V.θ (ptSpec _ x)).asIdeal := by
  rw [← ptSpec_ptMap]
  have h := (near.map (continuous_ptMap (Spec.map V.θ))).map (ptSpec _).continuous
  rw [← bpt_comp, V.site, here_prime] at h
  exact h.mem_open (PrimeSpectrum.basicOpen V.d).isOpen V.avoid

end Vessel

lemma tr_comp {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k} (f : A ⟶ B) (g : B ⟶ C)
    (q : Polynomial A) : tr g (tr f q) = tr (f ≫ g) q :=
  Polynomial.map_map ..

namespace Vessel.Split
variable {V : Vessel M} (S : V.Split)

lemma coords (i : I σ ρ) : S.dispatch.coords i = M.path.hom (var i) := by
  rcases i with _ | (i|i)
  · rfl
  · rfl
  · exact (M.path_new i).symm

lemma base : S.dispatch.base = M.path.hom :=
  MvPolynomial.algHom_ext (fun i => (MvPolynomial.aeval_X ..).trans (S.coords i))

private lemma congr :
    Polynomial.C (var none) ∣ V.χ - tr back S.f * tr back S.g := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [← face_eq_zero]
  suffices tr face (V.χ - tr back S.f * tr back S.g) = 0 by
    simpa only [tr, Polynomial.coeff_map, Polynomial.coeff_zero] using!
      congrArg (·.coeff i) this
  unfold tr
  rw [Polynomial.map_sub, ← Polynomial.map_mul, S.prod]
  change V.φ - tr face (tr back V.φ) = 0
  rw [tr_comp, back_face]
  exact sub_eq_zero.mpr (Polynomial.map_id ..).symm

set_option backward.isDefEq.respectTransparency.types false in
private lemma selected {K : Type} [Field K] [Algebra G.k K] (y : D.R →ₐ[G.k] K)
    (near : D.point y ⤳ bpt D.site) (zero : y S.dispatch.t = 0)
    (ai : AlgebraicIndependent G.k (fun i => y (S.dispatch.coords (some i)))) :
    let v := M.path ≫ CommAlgCat.ofHom y
    ((tr v (tr back S.f)).IsRoot (y S.dispatch.h) ↔ D.point y ∈ D.sel) ∧
    ((tr v (tr back S.g)).IsRoot (y S.dispatch.h) ↔ D.point y ∉ D.sel) := by
  intro v
  have sq : IsPushout (into V.χ) face V.faceBox (into V.φ) := changeBox_pushout ..
  let b := back ≫ v
  have w : into V.χ ≫ V.θ ≫ CommAlgCat.ofHom y = face ≫ b := by
    rw [← Category.assoc, V.into_θ]
    exact (face_back (f := v) zero).symm
  obtain ⟨c, e, e'⟩ := sq.exists_desc _ _ w
  let z := primeMap c ⊥
  have inj : Injective b.hom := by
    have h : b = poly (fun i => y (S.dispatch.coords (some i))) := by
      refine poly_ext (fun i => ?_)
      rw [poly_var, S.coords]
      change y (M.path.hom (back.hom _)) = _
      rw [back_var]
    rw [h]
    exact ai
  have gen : V.Generic z := by
    change primeMap _ (primeMap _ _) = _
    rw [← primeMap_comp, e']
    exact PrimeSpectrum.ext (Ideal.ext fun _ => map_eq_zero_iff b.hom inj)
  have match_pt : z ∈ V.palette ↔ D.point y ∈ D.sel := by
    refine V.match_palette ?_ (V.avoid_near near) gen
    rw [Raw.point, ptSpec_point, ← primeMap_comp, ← e, primeMap_comp]
  have seed_eq : c.hom (seed V.φ) = y S.dispatch.h := by
    rw [← show V.faceBox.hom (seed V.χ) = seed V.φ from changeBox_seed ..]
    exact congrArg (·.hom (seed V.χ)) e
  have crit (q) : (tr v (tr back q)).IsRoot (y S.dispatch.h) ↔ form V.φ q ∈ z.asIdeal := by
    change _ ↔ c.hom (form _ _) = 0
    rw [map_form, e', seed_eq, tr_comp, Polynomial.IsRoot]
    rw [← eval_tr]
  rw [crit, crit, ← match_pt]
  exact S.mask z gen

lemma works : S.dispatch.Works where
  pow_t := M.path_s
  pow_w := M.path_u
  pow_z i := M.power (some (.inr i))
  center := V.center
  root := by
    rw [S.base]
    change (tr M.path V.χ).IsRoot (V.θ.hom _)
    rw [Polynomial.IsRoot, eval_tr, ← V.into_θ, equation]
  rat i := by
    rw [S.base]
    change M.path.hom V.Δ * M.send.hom (M.v i) =
      (tr M.path (V.numer i)).eval (V.θ.hom _)
    rw [eval_tr, ← V.into_θ, ← map_form, V.into_θ]
    change M.send.hom (M.adjusted.hom V.Δ) * _ = M.send.hom (V.project.hom _)
    rw [V.formula, map_mul]
  ne := V.ne
  monic := V.mon
  separable v := V.sep v.toRingHom
  F_monic := S.mf.map _
  Fc_monic := S.mg.map _
  congr := S.congr
  selected y near zero gen := by
    rw [S.base]
    exact S.selected y near zero gen
  lift v deep gen H small solution := by
    rw [S.base]
    exact V.prolong (CommAlgCat.ofHom v) deep gen H small solution

lemma cost : S.dispatch.cost = (tr origin S.f).rootMultiplicity 0 := by
  change (tr origin (tr back S.f)).rootMultiplicity 0 = _
  rw [tr_comp, back_origin]

end Vessel.Split

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
