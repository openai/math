module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Restriction
public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Simple
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Cr

/-!
# Common polynomial with coefficients

We use theorem F's compatibility also for composites with rational
coefficient scalars. Universal determinant interpolation gives
coefficients to write the Frobenius polynomial on a block as a
linear combination of Frobenius polynomials on such composites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Module Arith Arith.Local Deep Filter
variable {E : IntermediateField ℚ ℂ}
variable {d : Type} [DecidableEq d] [Fintype d]

section Universal

variable {R S : Type} [CommRing R] [CommRing S]

lemma rev_mul (A : Matrix n m R) (B : Matrix m n R) :
    (A * B).charpolyRev = (B * A).charpolyRev := by
  rw [charpolyRev, charpolyRev, Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul,
    det_one_sub_mul_comm, Matrix.mul_smul]

open MvPolynomial

omit [DecidableEq d] [Fintype d] in
private lemma interpolate_span [Algebra E R]
    (P : MvPolynomial d R) (x : d → E) (V : Submodule E R)
    (h : ∀ y : d → ℚ,
      eval (algebraMap E R ∘ algebraMap ℚ E ∘ y) P ∈ V) :
    eval (algebraMap E R ∘ x) P ∈ V := by
  by_contra hh
  obtain ⟨f,ne,z⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hh inferInstance
  have : ∃ Q : MvPolynomial d E, ∀ t : d → E,
      eval t Q = f (eval (algebraMap E R ∘ t) P) := by
    clear ne h hh
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨C (f c), fun _ => by simp⟩
    | add _ _ p q =>
      obtain ⟨a,ha⟩ := p
      obtain ⟨b,hb⟩ := q
      exact ⟨a+b, fun _ => by rw [map_add, map_add, map_add, ha, hb]⟩
    | mul_X _ i p =>
      obtain ⟨a,ha⟩ := p
      refine ⟨X i * a, fun t => ?_⟩
      rw [map_mul, map_mul, eval_X, eval_X, Function.comp_apply,
        mul_comm _ (algebraMap _ _ (t i)), ← Algebra.smul_def, f.map_smul, smul_eq_mul, ha]
  obtain ⟨Q,q⟩ := this
  have e : Q = 0 := by
    refine MvPolynomial.funext_set _
      (fun _ => Set.infinite_range_of_injective (algebraMap ℚ E).injective) ?_
    intro y hy
    choose t et using fun i => hy i (Set.mem_univ _)
    rw [show y = algebraMap ℚ E ∘ t from (funext et).symm, q, map_zero]
    rw [← Submodule.mem_bot (R:=E), ← z]
    exact Submodule.mem_map_of_mem (h t)
  rw [← q, e, map_zero] at ne
  exact ne rfl

variable [Algebra ℚ R]
variable (b : Basis d ℚ E)

/- Rational linearity of coefficient multiplication. -/
omit [DecidableEq d] [Fintype n] in
private lemma sco_combination (y : d → ℚ) :
    ∑ i, (algebraMap ℚ R (y i)) • sco b n R (b i) =
      sco b n R (∑ i, y i • b i) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sco, of_apply]
  split
  · simp only [map_mul, map_sum, Finset.sum_mul, smul_mul_assoc,
      map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  · simp

variable [NumberField E]

private def proj (n : Type) [DecidableEq n] [Fintype n] (l : E →+* S) :=
  slot b n l * pick b n l

private lemma det_span [Algebra E R] (A : Matrix (n × d) (n × d) R) :
    (1 - A * proj b n (algebraMap E R)).det ∈
      Submodule.span E (Set.range fun e => (1 - A * sco b n R e).det) := by
  let P := (1 - A.map (C (σ:=d)) *
    ∑ i, (X i : MvPolynomial d R) • (sco b n R (b i)).map (C (σ:=d))).det
  have ep (y) : eval y P = (1 - A * ∑ i, y i • sco b n R (b i)).det := by
    unfold P
    rw [RingHom.map_det, map_sub, map_one, map_mul]
    congr 3
    · ext; simp
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext; simp
  rw [proj, slot_pick, ← ep (fun i => algebraMap E R (b.traceDual i))]
  refine interpolate_span P b.traceDual _ ?_
  intro y
  rw [ep]
  simp only [Function.comp_apply, compat_rat, sco_combination]
  exact Submodule.subset_span (Set.mem_range_self _)

private lemma universal_det :
    ∃ w : E →₀ E, ∀ {S : Type} [CommRing S] [Algebra ℚ S] (l : E →+* S)
      (A : Matrix (n × d) (n × d) S),
      (1 - A * proj b n l).det =
        ∑ e ∈ w.support, l (w e) * (1 - A * sco b n S e).det := by
  let X := mvPolynomialX (n × d) (n × d) E
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (det_span b X)
  refine ⟨w, ?_⟩
  intro S _ _ l A
  let f := eval₂Hom l (fun ij : (n × d) × (n × d) => A ij.1 ij.2)
  have eX : X.map f = A := by ext; simp [X,f]
  have ec (x) : f (algebraMap E _ x) = l x := eval₂Hom_C _ _ _
  have eD (B) : f (1 - X * B).det = (1 - A * B.map f).det := by
    rw [f.map_det, map_sub, map_one, map_mul]
    rw [← eX]
    rfl
  have := congrArg f hw.symm
  rw [eD, proj, Matrix.map_mul, map_slot, map_pick,
    show f.comp (algebraMap E _) = l from RingHom.ext ec] at this
  exact this.trans (by simp only [Finsupp.sum, Algebra.smul_def, map_sum, map_mul, ec, eD, map_sco])

/-- Universal block-polynomial interpolation weights. -/
lemma interpolate_cut :
    ∃ w : E →₀ E, ∀ {S : Type} [CommRing S] [Algebra ℚ S] (l : E →+* S)
      (A : Matrix (n × d) (n × d) S),
      (cut b l A).charpolyRev =
        ∑ e ∈ w.support, Polynomial.C (l (w e)) * (A * sco b n S e).charpolyRev := by
  obtain ⟨w,hw⟩ := universal_det (n:=n) b
  refine ⟨w, ?_⟩
  intro S _ _ l A
  let A' := (Polynomial.X : Polynomial S) • A.map Polynomial.C
  have t (B) : (A * B).charpolyRev = (1 - A' * B.map Polynomial.C).det := by
    rw [charpolyRev, Matrix.map_mul, ← Matrix.smul_mul]
  rw [cut, Matrix.mul_assoc, rev_mul, Matrix.mul_assoc, t, Matrix.map_mul,
    map_slot, map_pick, ← proj, hw]
  exact Finset.sum_congr rfl fun e _ => by rw [t, map_sco]; rfl

end Universal

variable [NumberField E]
variable (b : Basis d ℚ E)

open Polynomial in
lemma through_tests :
    ∃ s : Finset E, ∀ f : E → Polynomial ℚ, ∃ D : Polynomial E,
      ∀ {L R : Type} [Field L] [Algebra ℚ L] [CommRing R] [Algebra ℚ R]
        (A : Matrix (n × d) (n × d) L) (i : L →+* ℂ) (k : L →+* R) (l : E →+* R),
        (∀ e ∈ s, (A.map i * sco b n ℂ e).charpoly = (f e).map (algebraMap ℚ ℂ)) →
        (cut b l (A.map k)).charpolyRev = D.map l := by
  obtain ⟨w,hw⟩ := interpolate_cut (n:=n) b
  refine ⟨w.support, fun f => ⟨
    ∑ e ∈ w.support, C (w e) * (f e).reverse.map (algebraMap ℚ E), ?_⟩⟩
  intro L R _ _ _ _ A i k l h
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  rw [hw, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hi : (A * sco b n L e).charpoly = (f e).map (algebraMap ℚ L) := by
    apply Polynomial.map_injective i i.injective
    rw [← Matrix.charpoly_map, Matrix.map_mul, map_sco,
      h e he, Polynomial.map_map, RingHom.ext_rat (i.comp _) (algebraMap ℚ ℂ)]
  rw [Polynomial.map_mul, map_C, ← reverse_charpoly, ← map_sco b k, ← Matrix.map_mul,
    Matrix.charpoly_map, hi, Polynomial.map_map, Polynomial.map_map,
    RingHom.ext_rat (k.comp _) (algebraMap ℚ R),
    RingHom.ext_rat (l.comp _) (algebraMap ℚ R)]
  congr 1
  ext
  rw [coeff_reverse, natDegree_map_eq_of_injective (algebraMap ℚ R).injective,
    coeff_map, coeff_map, coeff_reverse]

variable {p : Nat.Primes}
variable {b} [NumberField K] {geo : Pred K}
variable {X : Sys K (n × d)} {U : Fam (Tag K) n}

section PE

variable {q : ℕ} [Fact q.Prime] {B : Type} [CommRing B] [Algebra ℚ_[q] B]

/-- Scalar from the second tensor factor. -/
abbrev inPE (q : ℕ) [Fact q.Prime] (B : Type) [CommRing B] [Algebra ℚ_[q] B] :
    B →ₐ[ℚ_[q]] PE q B := Algebra.TensorProduct.includeRight

def coeffPE (l : E →+* Qpbar q) (B : Type) [CommRing B] [Algebra ℚ_[q] B] :
    E →+* PE q B :=
  (algebraMap (Qpbar q) _).comp l

variable (b)

/-- Embedding block in PE of a matrix. -/
def cutPE (l : E →+* Qpbar q) (A : Matrix (n × d) (n × d) B) :
    Matrix n n (PE q B) :=
  cut b (coeffPE l B) (A.map (inPE q B))

end PE

lemma IsRes.eventually_poly (hx : IsRes b geo U X)
    (dr : X.IsDeRham)
    (tr : X.TraceAgreement pPhi) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, X.Crystalline p ι →
      ∃ D : Polynomial E,
        (∀ ℓ, ℓ ≠ p → ∀ (j : Idn ℓ) g, IsGeoFrobK K ι g →
          (V U j g).charpolyRev = D.map (j.coeff E)) ∧
        (∀ j : Idn p, (cutPE b (j.coeff E) (X.crLocal p ι)).charpolyRev =
          D.map (coeffPE (j.coeff E) _)) := by
  obtain ⟨s,hs⟩ := through_tests (n:=n) b
  have hh := eventually_all.mpr (fun e : s => tr _ (hx.hom e))
  filter_upwards [hh] with p hp
  intro ι hc
  choose! f hf using fun e he => hp ⟨e,he⟩ ι
  obtain ⟨D,hD⟩ := hs f
  refine ⟨D, fun ℓ ne j g hg => ?_, fun j => ?_⟩
  · rw [← hx.cut_V]
    apply hD _ (stdEmb ℓ)
    intro e he
    have h : (X.rhoAdic ℓ g).val.map (stdEmb ℓ) = (X.rho ℓ g).val :=
      congrArg Units.val (dr.etale.map_rhoAdic ℓ g)
    rw [h]
    exact (hf e he).2 ℓ ne g hg
  · exact hD (X.crLocal p ι) (localEmb K ι) (inPE p _).toRingHom
      (coeffPE (j.coeff E) _) (fun e he => by
        rw [hc.inverse.crLocal_emb dr, ← hx.normalized e]
        exact (hf e he).1)

omit [NumberField E] in
lemma Common.unique (ctx : Context geo) (hu : Obj geo E U) {ι ι' : qbar →+* Qpbar p}
    {D D' : Polynomial E} (h : Common (p:=p) U ι D) (h' : Common (p:=p) U ι' D')
    (hp : SamePlace K ι ι') : D = D' := by
  obtain ⟨σ,s⟩ := hp.isGeoFrobK
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι'
  obtain ⟨ℓ,ne⟩ := exists_ne p
  obtain ⟨j⟩ := idn_nonempty ℓ
  have m (x y) : V U j (x*y) = V U j x * V U j y := by
    rw [V, (hu.rep ctx j).2.1, Units.val_mul, Matrix.map_mul]
    rfl
  apply Polynomial.map_injective _ (j.coeff E).injective
  rw [← (h.away ne j).2 _ ((s g).mp hg), ← (h'.away ne j).2 g hg,
    m, rev_mul, ← m, ← mul_assoc, inv_mul_cancel, one_mul]

lemma IsRes.polynomials (ctx : Context geo) (hx : IsRes b geo U X)
    (good : ∀ {n : FI} {X : Sys K n}, geo X → X.GoodEtale)
    (dr : X.IsDeRham)
    (tr : X.TraceAgreement pPhi)
    (cr : ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, X.Crystalline p ι)
    (frame : ∀ (p : Nat.Primes) ι (hu : localField K ι ≤ unram p),
      X.Crystalline p ι → ∀ j : Idn p,
      ∃ M, CrFrame ι (V U j) hu M (cutPE b (j.coeff E) (X.crLocal p ι))) :
    ∀ᶠ v : FinPlace K in cofinite, ∃ D : Polynomial E,
      ∀ ι : qbar →+* Qpbar v.resPrime, finPlace K ι = v →
        Common (p:=v.resPrime) U ι D := by
  have hu := hx.obj ctx
  have h : ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, ∃ D : Polynomial E, Common (p:=p) U ι D := by
    filter_upwards [cr, eventually_localField_le_unram K, hu.unram ctx good,
      hx.eventually_poly dr tr] with p hc hv he hp
    intro ι
    obtain ⟨D,away,c⟩ := hp ι (hc ι)
    refine ⟨D, fun {ℓ} ne j => ⟨he ℓ ne j ι, away ℓ ne j⟩, fun j => ?_⟩
    obtain ⟨M,f⟩ := frame p ι (hv ι) (hc ι) j
    exact ⟨_,M,_,f,c j⟩
  have rp : Tendsto (fun v : FinPlace K => v.resPrime) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun p _ =>
      (FinPlace.finite_resPrime K p.val).subset fun _ he => congrArg Subtype.val he
  filter_upwards [rp.eventually h] with v hv
  obtain ⟨ι,hi⟩ := exists_finPlace K v
  obtain ⟨D,hD⟩ := hv ι
  refine ⟨D, fun ι' hi' => ?_⟩
  obtain ⟨D',hD'⟩ := hv ι'
  rwa [hD.unique ctx hu hD' ((finPlace_eq_iff ..).mp (hi.trans hi'.symm))]

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
