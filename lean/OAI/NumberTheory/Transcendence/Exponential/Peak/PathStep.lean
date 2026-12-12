module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Path
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Reach
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Geom
public import OAI.NumberTheory.Transcendence.Exponential.Peak.DualTate
import OAI.NumberTheory.Transcendence.Curves.Integrals.Systems
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# The path presentation of a peak letter

After extending the number field, we want to generate the system on Λ
(analytic comparison + finite-prime slots), hence also its dual-Tate, by
paths. Reaching a given basis vector via a logarithm is done in Reach;
we check compatibility with paths on both de Rham and étale sides here.

Étale compatibility: via a division cover of the affine curve, a degree-one
path class gives a division value (endpoint difference upstairs). Its
analytic interpretation follows from log increments; Galois compatibility
follows from profinite-path transport. We spell out the finite-level
identification.

The final argument works with integral matrices throughout. Thus when
considering the slot for one prime, no analytic limit interchange is needed
and the chosen coefficient embedding always acts on the spanning map as
required.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open Curves AGp CategoryTheory AlgebraicGeometry Matrix

namespace Peak

section Lift

open CategoryTheory.Limits

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable [Algebra.FiniteType k A]

local instance ft (B : FinEt k A) : Algebra.FiniteType k B :=
  .trans (S := A) inferInstance inferInstance

def project (B : FinEt k A) : SFT.aff k B ⟶ SFT.aff k A :=
  SFT.affMap (IsScalarTower.toAlgHom k A B)

lemma exists_spec {X : Scheme.{0}} (u : X ⟶ Sp A)
    [IsFinite u] [Etale u] [Surjective u] :
    ∃ (B : FinEt k A) (s : Sp B ⟶ X),
      Surjective (project B).hom ∧ s ≫ u = (project B).hom := by
  have := isAffine_of_isAffineHom u
  let R := Γ(X, ⊤)
  let s : Sp R ⟶ X := X.isoSpec.inv
  let := (Sp.pre (s ≫ u)).toAlgebra
  have e : Sp.map (algebraMap A R) = s ≫ u := Sp.map_pre _
  have hf : IsFinite (Sp.map (algebraMap A R)) := by rw [e]; infer_instance
  have he : Etale (Sp.map (algebraMap A R)) := by rw [e]; infer_instance
  have : Module.Finite A R := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff _).mp hf)
  have : Algebra.Etale A R := RingHom.etale_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp he)
  refine ⟨.of k A R, s, ?_, e.symm⟩
  change Surjective (Sp.map (algebraMap A R))
  rw [e]
  infer_instance

variable {ι : k →+* ℂ}

lemma pt_project (B : FinEt k A) (z : Sol ι B) :
    (project B).pt z.affPt = (B.proj ι z).affPt :=
  (z.affPt_comp (IsScalarTower.toAlgHom k A B)).symm

lemma fiber_nonempty (B : FinEt k A) [Surjective (project B).hom] (x : Sol ι A) :
    Nonempty (B.Fiber x) := by
  obtain ⟨z,h⟩ := (project B).ac_surjective x.affPt
  obtain ⟨z,rfl⟩ := Sol.affPt_bijective.surjective z
  rw [pt_project] at h
  exact ⟨B.fiberEquiv x ⟨z, Sol.affPt_bijective.injective h⟩⟩

lemma exists_cover {X Y : SchFT k} (f : SFT.aff k A ⟶ X)
    (p : Y ⟶ X) [IsFinite p.hom] [Etale p.hom] [Surjective p.hom] :
    ∃ (B : FinEt k A) (g : SFT.aff k B ⟶ Y), Surjective (project B).hom ∧
      g ≫ p = project B ≫ f := by
  obtain ⟨B,s,hs,h⟩ := exists_spec (k := k) (pullback.fst f.hom p.hom)
  let t := s ≫ pullback.snd f.hom p.hom
  have e : t ≫ p.hom = (project B).hom ≫ f.hom := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, h]
  refine ⟨B, ⟨t,?_⟩, hs, SFT.Hom.ext e⟩
  rw [← p.over, ← Category.assoc, e, Category.assoc, f.over, (project B).over]

variable {B : FinEt k A} {x y : Sol ι A}

/-- Transport endpoint, by ordinary path lifting. The path lifting calculation
here also occurs in BarKill; we use it directly to avoid heavier imports. -/
lemma transport_affLog [ExpTheory] {G : AGp (Sp k)}
    {n : ℕ} [NeZero n] (f : SFT.aff k A ⟶ G.alg) (g : SFT.aff k B ⟶ G.alg)
    (w : g ≫ (n : G.End).alg = project B ≫ f)
    (δ : πpath x y) (u : B.Fiber x) :
    G.exp _ ((n : ℂ)⁻¹ • affLog f δ) =
      G.affRun g (B.point (B.tr (.of δ) u)) - G.affRun g (B.point u) := by
  obtain ⟨p⟩ := δ
  let v := B.tr (.of (.mk p)) u
  obtain ⟨q,hq⟩ : ∃ q : Path (B.point u) (B.point v), ∀ t, B.proj ι (q t) = p t := by
    have h : B.tr (.of (.mk p)) u = v := rfl
    rw [FinEt.tr, PathAction.proAct_of] at h
    have e := (B.fiberIso ι).symm.commutes (.mk p) u
    rw [h, Covering.act] at e
    have c := (B.proj_finCovering ι).covering
    have r := p.source.trans (B.proj_point u).symm
    exact ⟨⟨c.liftPath p.toContinuousMap (B.point u) r, c.liftPath_zero _ _ r,
      congrArg Subtype.val e⟩, congrFun (c.liftPath_lifts _ _ r)⟩
  have hz : (n : G.End).d _ (affLog g (.mk q)) = affLog f (.mk p) := by
    rw [affLog_mk, affLog_mk, ← pathLog_pt]
    refine pathLog_congr (fun t => ?_)
    change _ = G.run f (p t).affPt
    rw [← hq, ← pt_project, ← run_comp, ← w, run_comp, run_alg]
    rfl
  refine Eq.trans ?_ (exp_affLog g (.mk q))
  refine congrArg (G.exp _) ?_
  change (n : ℂ)⁻¹ • affLog f (.mk p) = _
  rw [← hz]
  simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

lemma affRun_conj {G : AGp (Sp k)} (f : SFT.aff k A ⟶ G.alg)
    (σ : Gal(ℂ/ℚ)) (e : (Sp.pt ι).map σ.toAlgHom.toRingHom = Sp.pt ι) (h : Sol.Conj σ x y) :
    G.map _ e (G.affRun f x) = G.affRun f y := by
  refine pt.ext (Scheme.pt.ext ?_)
  change Sp.map _ ≫ Sp.map x.toRingHom ≫ f.hom = Sp.map y.toRingHom ≫ f.hom
  have hm : σ.toAlgHom.toRingHom.comp x.toRingHom = y.toRingHom := RingHom.ext h
  rw [← Category.assoc, ← Sp.map_comp, hm]

end Lift

attribute [local instance] ft

variable {K : IntermediateField ℚ ℂ} {ι : Type}

variable [ExpTheory]
variable {A : Type} [CommRing A] [Algebra K A] [SmoothCurve K A]
variable {α : Type} [Finite α] [DecidableEq α] (F : PathFrame K A α)
variable (P : Peak K ι)

structure Feed where
  f : SFT.aff K A ⟶ P.G.alg
  u : P.L
  endpoint : P.G.affRun f F.yc - P.G.affRun f F.xc = P.G.ratMap _ (P.j u)

namespace Feed

variable {F P} (r : Feed F P)

def val (γ : πpath F.xc F.yc) : P.Lambda where
  log := affLog r.f γ
  u := r.u
  exp_log := (exp_affLog _ _).trans r.endpoint

omit [ExpTheory] [SmoothCurve K A] [Finite α] [DecidableEq α] in
lemma betti_coeff {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (γ : πpath F.xc F.yc) :
    φ ∘ (F.b.betti R 1 γ).coeff = (F.b.betti S 1 γ).coeff := by
  rw [← F.b.map_betti φ γ]
  ext w
  simp [Series.coeff_eq, -PathBasis.map_betti]

omit [ExpTheory] [SmoothCurve K A] in
lemma integer_matrix (T : Matrix ι (Word α 1) ℂ)
    (h : ∀ (γ : πpath F.xc F.yc) i,
      (T *ᵥ (F.b.betti ℂ 1 γ).coeff) i ∈ (algebraMap ℤ ℂ).range) :
    ∃ M : Matrix ι (Word α 1) ℤ, M.map (algebraMap ℤ ℂ) = T := by
  have hv (v : Word α 1 → ℤ) (i) :
      (T *ᵥ (algebraMap ℤ ℂ ∘ v)) i ∈ (algebraMap ℤ ℂ).range := by
    let g := ((LinearMap.proj i).comp T.mulVecLin).restrictScalars ℤ ∘ₗ
      LinearMap.piMap (fun _ => Algebra.linearMap ℤ ℂ)
    have : (⊤ : Submodule ℤ _) ≤ (Algebra.linearMap ℤ ℂ).range.comap g := by
      rw [← F.b.span_betti_coeff F.xc F.yc, Submodule.span_le]
      rintro _ ⟨γ,rfl⟩
      change (T *ᵥ (algebraMap ℤ ℂ ∘ (F.b.betti ℤ 1 γ).coeff)) i ∈ (algebraMap ℤ ℂ).range
      rw [betti_coeff]; exact h ..
    exact this (show v ∈ _ from trivial)
  have hh (i j) : T i j ∈ (algebraMap ℤ ℂ).range := by
    have e : algebraMap ℤ ℂ ∘ Pi.single j 1 = Pi.single j (1 : ℂ) := by
      ext; simp [Pi.single_apply]
    have := hv (Pi.single j 1) i
    rw [e] at this
    simpa using this
  choose t ht using hh
  exact ⟨Matrix.of t, Matrix.ext ht⟩

variable [Fintype ι]

def Mat (M : Matrix ι (Word α 1) ℤ) : Prop :=
  ∀ γ, M *ᵥ (F.b.betti ℤ 1 γ).coeff = P.b.equivFun (r.val γ)

lemma exists_mat [DecidableEq ι] [CurveTopo] [Curves.Perfect] :
    ∃ (M : Matrix ι (Word α 1) ℤ) (D : Matrix ι (Word α 1) K),
      r.Mat M ∧
      P.Ω.val * M.map (algebraMap ℤ ℂ) = D.map (algebraMap K ℂ) * (F.vertex 1).P.val := by
  have : IsAnalyticCurve (Sol (algebraMap K ℂ) A) := analyticCurve
  choose ω hω using (exists_regularWord_affLog (σ := algebraMap K ℂ) r.f P.d)
  choose c hc using (fun i => iteratedIntegral_reduction (x := F.xc) (y := F.yc)
    (fun a => ⟨F.x a, rfl⟩) (fun a => ⟨F.y a, rfl⟩) F.basis.span 1 [ω i] (by simp))
  let D := Matrix.of c
  let R := D.map (algebraMap K ℂ) * (F.vertex 1).P.val
  have hR (γ : πpath F.xc F.yc) :
      R *ᵥ (F.b.betti ℂ 1 γ).coeff = P.dC.equivFun (r.val γ).log := by
    unfold R
    rw [← mulVec_mulVec, F.vertex_P, F.b.compGL_betti F.basis]
    ext i
    change _ = (extendBasis _ P.d).repr (affLog r.f γ) i
    rw [← hω, regularWord, hc]
    simp only [mulVec, dotProduct, Series.coeff_eq]
    rfl
  let T := (P.Ω⁻¹).val * R
  have hT (γ : πpath F.xc F.yc) :
      T *ᵥ (F.b.betti ℂ 1 γ).coeff = fun i => (P.b.equivFun (r.val γ) i : ℂ) := by
    unfold T
    rw [← mulVec_mulVec, hR, ← P.bC_symm_log (r.val γ), ← P.Ω_mulVec,
      mulVec_mulVec, Units.inv_mul, one_mulVec]
    rfl
  obtain ⟨M,hM⟩ := integer_matrix (F := F) T (by
    intro γ i; rw [hT]; exact ⟨_, by rfl⟩)
  refine ⟨M, D, fun γ => ?_, ?_⟩
  · ext i
    apply (FaithfulSMul.algebraMap_injective ℤ ℂ)
    rw [RingHom.map_mulVec, betti_coeff, hM, hT]
    rfl
  · rw [hM, show T = (P.Ω⁻¹).val * R from rfl, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

variable {r} {M : Matrix ι (Word α 1) ℤ}

omit [DecidableEq α] in
lemma Mat.map_betti (hM : r.Mat M) {R : Type} [CommRing R] (γ : πpath F.xc F.yc) :
    M.map (algebraMap ℤ R) *ᵥ (F.b.betti R 1 γ).coeff =
      fun i => (P.b.equivFun (r.val γ) i : R) := by
  ext i
  rw [← betti_coeff (algebraMap ℤ R), ← RingHom.map_mulVec, hM γ]; rfl

variable [NumberField K] [PeakGeometry] {n : ℕ} [NeZero n]

omit [DecidableEq α] in
lemma Mat.transport (hM : r.Mat M)
    (B : FinEt K A) (g : SFT.aff K B ⟶ P.G.alg)
    (w : g ≫ (n : P.G.End).alg = project B ≫ r.f)
    (p : ProPath F.xc F.yc) (u : B.Fiber F.xc) :
    ∃ a, P.Rep (M.map (algebraMap ℤ (ZMod n)) *ᵥ (F.b.proBetti (ZMod n) 1 p).coeff) a r.u ∧
      P.G.includeBar a = P.G.affRun g (B.point (B.tr p u)) - P.G.affRun g (B.point u) := by
  have h₁ : IsOpen {q : ProPath F.xc F.yc | F.b.proBetti (ZMod n) 1 q = F.b.proBetti (ZMod n) 1 p} :=
    (isOpen_discrete {_}).preimage F.b.continuous_proBetti
  have h₂ : IsOpen {q : ProPath F.xc F.yc | B.tr q u = B.tr p u} := B.lc _ _ u {_}
  obtain ⟨γ,h₃,h₄⟩ := ProPath.denseRange_of.exists_mem_open (h₁.inter h₂) ⟨p,rfl,rfl⟩
  dsimp only [Set.mem_ofPred_eq] at h₃ h₄
  rw [← h₃, ← h₄, PathBasis.proBetti_of, hM.map_betti]
  obtain ⟨a,ha⟩ := P.exists_division (r.val γ) n
  exact ⟨a, ⟨r.val γ, rfl, ha.symm, rfl⟩, ha.trans (transport_affLog _ g w γ u)⟩

variable [ProGalois] [DivisionTheory] [DecidableEq ι]

lemma Mat.gal (hM : r.Mat M)
    {V : Drive.Vertex K ι} (hV : P.IsLambda V) (τ : GK K) :
    (V.galMod n τ).val * M.map (algebraMap ℤ (ZMod n)) =
    M.map (algebraMap ℤ (ZMod n)) * ((F.vertex 1).galMod n τ).val := by
  refine F.b.matrix_ext F.xc F.yc (fun δ => ?_)
  let p := ProPath.of δ
  let q := ProPath.galK F.x F.y τ p
  have hc := ProPath.galK_rel F.x F.y τ p (galRes_liftGQ _)
  have hβ :
      ((F.vertex 1).galMod n τ).val *ᵥ (F.b.proBetti (ZMod n) 1 p).coeff =
        (F.b.proBetti (ZMod n) 1 q).coeff :=
    F.b.map_gal_proBetti _ _ _ (ZHat.continuous_mod n) τ p
  rw [← PathBasis.proBetti_of, ← mulVec_mulVec, ← mulVec_mulVec, hβ]
  obtain ⟨_,_,_⟩ := P.good.finite_etale (NeZero.pos n)
  obtain ⟨B,g,_,w⟩ := exists_cover r.f (n : P.G.End).alg
  obtain ⟨u⟩ := fiber_nonempty B F.xc
  let σ := liftGQ τ
  let u' : B.Fiber F.xc := Sol.conj σ hc.source u
  obtain ⟨a,ha,h⟩ := hM.transport _ g w p u
  obtain ⟨a',ha',h'⟩ := hM.transport _ g w q u'
  refine (hV.gal τ ha).unique (?_ : P.Rep _ _ _)
  suffices P.G.galPt τ a = a' from this.symm ▸ ha'
  apply P.G.includeBar_injective
  have e : (fiber K).map σ.toAlgHom.toRingHom = fiber K := by
    rw [fiber, Sp.pt_map]
    congr 1
    exact RingHom.ext hc.source.base
  trans P.G.map _ e (P.G.includeBar a)
  · rw [includeBar, galPt, AGp.map_map, AGp.map_map]
    exact DFunLike.congr_fun (map_congr
      (RingHom.ext (fun x => (liftGQ_apply _ x).symm))) _
  have h₀ : Sol.Conj σ u u' := fun _ => rfl
  rw [h,h', map_sub,
    affRun_conj _ _ e (show Sol.Conj σ (B.point u) (B.point u') from h₀),
    affRun_conj _ _ e
      (show Sol.Conj σ _ (B.point (B.tr q u')) from hc.tr B h₀)]

end Feed
end Peak

open Drive Groups

namespace Peak

variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma isHom_integer {α : Type} [Fintype α] [DecidableEq α]
    (X : Vertex K α) (Y : Vertex K ι) (S)
    (M : Matrix ι α ℤ) (D : Matrix ι α K)
    (hD : Y.P.val * M.map (algebraMap ℤ ℂ) = D.map (algebraMap K ℂ) * X.P.val)
    (hM : ∀ (n : ℕ) [NeZero n] (τ : GK K),
      (Y.galMod n τ).val * M.map (algebraMap ℤ (ZMod n)) =
      M.map (algebraMap ℤ (ZMod n)) * (X.galMod n τ).val) :
    (X.sys S).IsHom (Y.sys S) (M.map (algebraMap ℤ ℂ)) := by
  let B := M.map (algebraMap ℤ ZHat)
  have bm {R : Type} [CommRing R] (φ : ZHat →+* R) : B.map φ = M.map (algebraMap ℤ R) := by
    ext; simp [B]
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨M.map (algebraMap ℤ ℚ), by ext; simp⟩
  · rw [(RSys.dR_eq_iff (X.sys S) (Y.sys S)).mpr hD.symm]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨D, rfl⟩).weaken (nf_le_qbar K)
  rintro ⟨p,τ⟩
  have e : B * (X.gal τ).val = (Y.gal τ).val * B := by
    ext i j : 1
    refine ZHat.eq_of_mod (fun n _ => ?_)
    have : (B * (X.gal τ).val).map (ZHat.mod n) =
        ((Y.gal τ).val * B).map (ZHat.mod n) := by
      rw [Matrix.map_mul, Matrix.map_mul, bm]
      exact (hM n τ).symm
    exact congrFun (congrFun this i) j
  let φ := (Arith.Local.stdEmbInt p.val).comp (ZHat.proj p.val)
  have := congrArg (fun x => Matrix.map x φ) e
  rw [Matrix.map_mul, Matrix.map_mul, bm] at this
  exact this

variable [PeakGeometry] [DivisionTheory] [ExpTheory] [CurveTopo] [FreeCurve] [Curves.Perfect]
  [ProGalois]
variable {P : Peak K ι} {V : Vertex K ι}

lemma IsLambda.hit (h : P.IsLambda V) (i : ι) (hr : Reach (P.b i).log) (S : Set Nat.Primes) :
    ∃ (n : FI) (X : RSys qbar (↥S × ↥(GK K)) n) (T : Matrix ι n ℂ),
      PathGenerated X ∧ X.IsHom (V.sys S) T ∧ Pi.single i 1 ∈ T.mulVecLin.range := by
  obtain ⟨A, _, _, _, f, x, y, γ, _, -, he⟩ := hr
  obtain ⟨α, _, F, rfl, rfl⟩ := PathFrame.exists_frame x y
  classical
  have he' : affLog f (.mk γ) = (P.b i).log := he
  let r : Feed F P := ⟨f, (P.b i).u, by
    rw [← (P.b i).exp_log, ← he', exp_affLog]
    rfl⟩
  have hv : r.val (.mk γ) = P.b i := AGp.Lambda.ext he' rfl
  obtain ⟨M,D,hM,hD⟩ := r.exists_mat
  refine ⟨⟨_⟩, F.sys 1 S, _, F.pathGenerated _ _,
    isHom_integer _ _ _ M D (h.period.symm ▸ hD) (fun _ _ => hM.gal h), ?_⟩
  refine ⟨_, (hM.map_betti (.mk γ)).trans ?_⟩
  rw [hv]
  ext j
  simp [Pi.single_apply, eq_comm]

lemma IsLambda.path [CurvePathGeneration] [Spread.BasicFacts.{0}] (h : P.IsLambda V) (S) :
    PotentialPathGenerated (V.sys S) := by
  refine .of_span (fun W hw => ?_)
  obtain ⟨i,hi⟩ : ∃ i, Pi.single i (1 : ℂ) ∉ W := by
    by_contra! h'
    exact hw (top_unique (by
      rw [← (Pi.basisFun ℂ ι).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      simpa using h' i))
  obtain ⟨L, _, g, Q, hQ, hr⟩ := h.reach i
  obtain ⟨n,X,T,p,t,u⟩ := hQ.hit i hr S
  exact ⟨L, inferInstance, g, n, X, T, p, t, fun e => hi (e u)⟩

end Peak

public theorem PeakPath.assemblyStep [PeakGeometry] [DivisionTheory] [ExpTheory]
    [CurveTopo] [FreeLine] [FreeCurve] [Curves.Perfect] [ProGalois] [CurvePathGeneration]
    [Spread.BasicFacts.{0}] : PeakPath where
  lambda h := h.path
  letter := by
    rintro _ _ _ _ _ _ _ ⟨V,h,rfl⟩ S
    exact (h.path S).dualTate

end OAI.NumberTheory.Transcendence.Exponential
