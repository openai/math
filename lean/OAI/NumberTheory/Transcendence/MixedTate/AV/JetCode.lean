module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineCode

/-!
# Jet code

Given a line bundle on a commutative algebraic group A over a field,
we construct a cocycle for the torsor of pointwise connections.
It has coefficients in the vector group for the dual of Lie A.

Each frame u gives a section of this torsor: think that we use the
trivial connection in the frame. Change of frame u → v changes
the section additively by dlog(v/u). Thus an invariant way to give
a value in the torsor is to give a 1-form in each frame, changing by
minus dlog(v/u) on overlaps.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {A : AGp (Sp k)}
  {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {s : (Sp k).pt R} {t : (Sp k).pt S}

/-- Vector group of the dual to Lie A. -/
def coLie (A : AGp (Sp k)) := stdVector (Sp k) (Fin A.dim)

def coCoords (A : AGp (Sp k)) : A.coLie.VectorCoords (Fin A.dim) :=
  stdVectorCoords ..

lemma isVector_coLie (A : AGp (Sp k)) : A.coLie.IsVector := A.coCoords.isVector

@[simp] lemma dim_coLie (A : AGp (Sp k)) : A.coLie.dim = A.dim :=
  A.coCoords.dim.trans (Fintype.card_fin _)

def coBasis (A : AGp (Sp k)) (s : (Sp k).pt R) :
    Module.Basis (Fin A.dim) R (A.Lie s) :=
  extendBasis s (Module.finBasis _ _)

@[simp] lemma lieMap_coBasis (φ : R →+* S) (h : s.map φ = t) (i : Fin A.dim) :
    A.lieMap φ h (A.coBasis s i) = A.coBasis t i := by
  let b := Module.finBasis k A.ratLie
  exact (congrArg (A.lieMap φ h) (extendBasis_apply s b i)).trans
    ((lieMap_extend φ h (b i)).trans (extendBasis_apply t b i).symm)

lemma extend_coBasis (i : Fin A.dim) :
    A.extend s (A.coBasis _ i) = A.coBasis s i := by
  let b := Module.finBasis k A.ratLie
  have e : A.coBasis (Sp.pt (.id k)) i = b i :=
    (extendBasis_apply (Sp.pt (.id k)) b i).trans (extend_id _)
  exact (congrArg (A.extend s) e).trans (extendBasis_apply s b i).symm

def coEval (A : AGp (Sp k)) (s : (Sp k).pt R) :
    A.coLie.pt s ≃+ (A.Lie s →ₗ[R] R) :=
  (A.coCoords.pt s).trans ((A.coBasis s).constr R).toAddEquiv

@[simp] lemma coEval_coBasis (x : A.coLie.pt s) (i : Fin A.dim) :
    A.coEval s x (A.coBasis s i) = A.coCoords.val x i :=
  (A.coBasis s).constr_basis R (A.coCoords.pt s x) i

lemma coEval_map (φ : R →+* S) (h : s.map φ = t) (x : A.coLie.pt s) (v : A.Lie s) :
    A.coEval t (A.coLie.map φ h x) (A.lieMap φ h v) = φ (A.coEval s x v) := by
  rw [← (A.coBasis s).sum_repr v]
  simp [-Module.Basis.sum_repr]

def coDiff (A : AGp (Sp k)) (s : (Sp k).pt R) :
    A.coLie.Lie s ≃ₗ[R] (A.Lie s →ₗ[R] R) :=
  (A.coCoords.lie s).trans ((A.coBasis s).constr R)

@[simp] lemma coDiff_coBasis (x : A.coLie.Lie s) (i : Fin A.dim) :
    A.coDiff s x (A.coBasis s i) = A.coCoords.lie s x i :=
  (A.coBasis s).constr_basis R (A.coCoords.lie s x) i

lemma coDiff_lieMap (φ : R →+* S) (h : s.map φ = t) (x : A.coLie.Lie s) (v : A.Lie s) :
    A.coDiff t (A.coLie.lieMap φ h x) (A.lieMap φ h v) = φ (A.coDiff s x v) := by
  rw [← (A.coBasis s).sum_repr v]
  simp [-Module.Basis.sum_repr]

lemma coDiff_extend (x : A.coLie.ratLie) (v : A.ratLie) :
    A.coDiff s (A.coLie.extend s x) (A.extend s v) = s.toRingHom (A.coDiff _ x v) :=
  coDiff_lieMap ..

/-! Derivatives on the algebraic group -/

def logDerivRaw (x : A.pt s) (u : A.alg.X.Rawˣ) : A.Lie s →ₗ[R] R :=
  x.val.eval (u⁻¹).val • derivRaw x u

lemma mul_logDerivRaw (x : A.pt s) (u : A.alg.X.Rawˣ) (v : A.Lie s) :
    x.val.eval u * logDerivRaw x u v = (translate x v).raw u := by
  rw [logDerivRaw,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← map_mul,
    Units.mul_inv,map_one,one_mul,derivRaw_apply]

lemma logDerivRaw_mul (x : A.pt s) (a b : A.alg.X.Rawˣ) :
    logDerivRaw x (a*b) = logDerivRaw x a + logDerivRaw x b := by
  ext v
  apply ((a*b).isUnit.map x.val.eval).mul_right_inj.mp
  rw [mul_logDerivRaw, Units.val_mul, Scheme.Hom.Tangent.raw_mul,
    ← mul_logDerivRaw x a,← mul_logDerivRaw x b,map_mul,LinearMap.add_apply]
  ring

lemma logDerivRaw_div (x : A.pt s) (a b : A.alg.X.Rawˣ) :
    logDerivRaw x (a/b) = logDerivRaw x a - logDerivRaw x b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← logDerivRaw_mul, div_mul_cancel]

lemma logDerivRaw_map (φ : R →+* S) (h : s.map φ = t) (x : A.pt s) {u : A.alg.X.Rawˣ}
    (hu : A.alg.X.RegAt x.val.support u) (v : A.Lie s) :
    logDerivRaw (A.map φ h x) u (A.lieMap φ h v) = φ (logDerivRaw x u v) := by
  apply (u.isUnit.map (A.map φ h x).val.eval).mul_right_inj.mp
  rw [mul_logDerivRaw, translate_lieMap_raw φ h x v _ hu,
    val_map,Scheme.pt.eval_map_of_reg _ _ _ hu,← map_mul,mul_logDerivRaw]

lemma logDerivRaw_local (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t) (x : A.pt s)
    (u : A.alg.X.Rawˣ) (v : A.Lie s) :
    logDerivRaw (A.map φ h x) u (A.lieMap φ h v) = φ (logDerivRaw x u v) := by
  apply (u.isUnit.map (A.map φ h x).val.eval).mul_right_inj.mp
  rw [mul_logDerivRaw, translate_lieMap, Scheme.Hom.tangentMap_raw,
    val_map,Scheme.pt.eval_map,← map_mul,mul_logDerivRaw]

/-- Section jet of an arbitrary frame. -/
def jetFrame (A : AGp (Sp k)) (u : A.alg.X.Rawˣ) : A.coLie.Cochain A.alg :=
  ⟨fun x => (A.coEval _).symm (logDerivRaw ((A.rawEquiv _).symm x) u)⟩

@[simp] lemma coEval_jetFrame (u : A.alg.X.Rawˣ) (x : A.pt s) :
    A.coEval s ((A.jetFrame u).val (A.rawEquiv _ x)) = logDerivRaw x u :=
  (A.coEval s).apply_symm_apply _

lemma jetFrame_div (u v : A.alg.X.Rawˣ) :
    A.jetFrame (u/v) = A.jetFrame u - A.jetFrame v := by
  ext1; simp [jetFrame,logDerivRaw_div]

lemma local_jetFrame (u : A.alg.X.Rawˣ) : (A.jetFrame u).Local := by
  constructor
  intro _ _ _ _ _ _ s t φ _ h x
  obtain ⟨x,rfl⟩ := (A.rawEquiv s).surjective x
  apply (A.coEval t).injective
  rw [transferPt_rawEquiv,coEval_jetFrame]
  apply (A.coBasis t).ext
  intro i
  rw [← lieMap_coBasis φ h, logDerivRaw_local,coEval_map,coEval_jetFrame]

lemma d_jetFrame_zero (φ : R →+* S) (h : s.map φ = t) (x : A.alg.pt s)
    {u : A.alg.X.Rawˣ} (hu : A.alg.X.RegAt x.val.support u) :
    (A.jetFrame u).d.val φ h x = 0 := by
  obtain ⟨x,rfl⟩ := (A.rawEquiv s).surjective x
  rw [Cochain.d_val, sub_eq_zero]
  apply (A.coEval t).injective
  rw [transferPt_rawEquiv,coEval_jetFrame]
  apply (A.coBasis t).ext
  intro i
  rw [← lieMap_coBasis φ h, logDerivRaw_map _ _ _ hu,coEval_map,coEval_jetFrame]

lemma reg_ratio {X : Scheme.{0}} {L : X.Line} {x : X} {u v : X.Rawˣ}
    (hu : L.RegAt x u.val) (hv : L.RegAt x v.val) :
    X.RegAt x (u/v : X.Rawˣ) := by
  rw [div_eq_mul_inv, mul_comm]
  exact hv.frame_iff'.mp hu

lemma exists_jetFrame (φ : R →+* S) (h : s.map φ = t) (x : A.alg.pt s)
    (L : A.alg.X.Line) :
    ∃ y, ∀ u : A.alg.X.Rawˣ, L.RegAt x.val.support u.val → (A.jetFrame u).d.val φ h x = y := by
  obtain ⟨v,hv⟩ := L.exists_frame' x.val.support
  refine ⟨(A.jetFrame v).d.val φ h x, fun u hu => ?_⟩
  simpa [jetFrame_div, sub_eq_zero] using d_jetFrame_zero φ h x (reg_ratio hu hv)

/-- The code with local sections the jets of frames. -/
def jetCode (A : AGp (Sp k)) (L : A.alg.X.Line) : A.coLie.Code A.alg where
  val φ h x := (exists_jetFrame φ h x L).choose
  cocycle φ h ψ h' x := by
    obtain ⟨u,hu⟩ := L.exists_frame' x.val.support
    have hu' : L.RegAt (transferPt _ φ h x).val.support u.val :=
      LineBundle.regAt_move _ _ hu
    rw [← (exists_jetFrame ..).choose_spec u hu,
      ← (exists_jetFrame ..).choose_spec u hu,
      ← (exists_jetFrame ..).choose_spec u hu', Code.cocycle _ φ h ψ h']

variable {L : A.alg.X.Line} {u : A.alg.X.Rawˣ}

lemma d_jetFrame (φ : R →+* S) (h : s.map φ = t) (x : A.alg.pt s)
    (hu : L.RegAt x.val.support u.val) :
    (A.jetFrame u).d.val φ h x = (A.jetCode L).val φ h x :=
  (exists_jetFrame φ h x L).choose_spec u hu

lemma local_jetCode (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t)
    (x : A.alg.pt s) (L : A.alg.X.Line) :
    (A.jetCode L).val φ h x = 0 := by
  obtain ⟨u,hu⟩ := L.exists_frame' x.val.support
  rw [← d_jetFrame _ _ _ hu, Cochain.d_val,(local_jetFrame u).map,sub_self]

lemma jetFrame_section {Y : SFT (Sp k)} (f : Y ⟶ A.alg)
    (hu : L.RegOn (Set.range f.hom) u.val) :
    ((A.jetFrame u).pull f).d = (A.jetCode L).pull f := by
  rw [Cochain.d_pull]
  ext1; rename_i y
  exact d_jetFrame _ _ _ (hu ⟨y.val.support,rfl⟩)

lemma jetCode_zlt (A : AGp (Sp k)) (L : A.alg.X.Line) : (A.jetCode L).ZLT := by
  intro x
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨U,hx,hU⟩ := hu.exists_regOn
  exact ⟨U,hx,_,jetFrame_section (u := u) _
    (by rw [SFT.openImm_hom,Scheme.Opens.range_ι]; exact hU)⟩

end OAI.NumberTheory.Transcendence.AGp
