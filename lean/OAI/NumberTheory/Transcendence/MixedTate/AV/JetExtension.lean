module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.JetCode
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeExt
import OAI.NumberTheory.Transcendence.MixedTate.AV.ProductTorsor

/-!
# Jet extension and splitting

For a line bundle on an abelian variety A, take an extension
representing the jet code. This means that in each frame we have
a local coordinate on the extension with values in (Lie A)*.

Choosing a frame at zero, we get in particular an identification
of Lie E with Lie A × (Lie A)*. This Lie splitting will be used
to trivialize the line bundle over Lie A analytically.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {A : AGp (Sp k)} {L : A.alg.X.Line}
  {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}

structure JetExtension (A : AGp (Sp k)) (L : A.alg.X.Line) where
  E : AGp (Sp k)
  i : A.coLie ⟶ E
  p : E ⟶ A
  r : (A.jetCode L).ExtRep i p
  a : A.alg.X.Rawˣ
  ha : L.RegAt (0 : A.ratPt).val.support a.val

lemma AbVar.jetExtension (h : A.AbVar) (L : A.alg.X.Line) :
    Nonempty (A.JetExtension L) := by
  obtain ⟨E,i,p,r,-⟩ := Code.exists_vector_ext h A.isVector_coLie (A.jetCode_zlt L) 0
  obtain ⟨a,ha⟩ := L.exists_frame' (0 : A.ratPt).val.support
  exact ⟨⟨E,i,p,r,a,ha⟩⟩

namespace JetExtension
variable (J : A.JetExtension L)

lemma seq : Extension J.i J.p := J.r.seq

abbrev vec : A.VecExt := ⟨J.E,A.coLie,J.i,J.p,A.isVector_coLie,J.seq⟩

lemma frame_zero (s : (Sp k).pt R) : L.RegAt (0 : A.pt s).val.support J.a.val := by
  rw [← map_zero (A.ratMap s)]
  exact LineBundle.regAt_move _ _ J.ha

/-- Local vector coordinate in the chart given by the frame u. -/
def t (u : A.alg.X.Rawˣ) (y : J.E.pt s) : A.Lie s →ₗ[R] R :=
  A.coEval s (J.r.val y) - logDerivRaw (J.p.pt s y) u

lemma change (u v : A.alg.X.Rawˣ) (y : J.E.pt s) :
    J.t u y - J.t v y = logDerivRaw (J.p.pt s y) (v/u) := by
  rw [t,t,logDerivRaw_div]; abel

lemma action (u : A.alg.X.Rawˣ) (y : J.E.pt s) (g : A.coLie.pt s) :
    J.t u (y + J.i.pt s g) = J.t u y + A.coEval s g := by
  rw [t,t,J.r.act,map_add,map_add,J.seq.zero_pt,add_zero]
  abel

/-! Regularity of t -/

def localCoord (u : A.alg.X.Rawˣ) : A.coLie.Cochain J.E.alg :=
  J.r.t - (A.jetFrame u).pull J.p.alg

lemma t_eq (u : A.alg.X.Rawˣ) (y : J.E.pt s) :
    J.t u y = A.coEval s ((J.localCoord u).val (J.E.rawEquiv _ y)) := by
  simp [localCoord,t, Code.ExtRep.val]

lemma localCoord_local (u : A.alg.X.Rawˣ) : (J.localCoord u).Local := by
  refine Cochain.Local.sub ?_ ((local_jetFrame u).pull _)
  constructor
  intros
  rw [J.r.t.move,J.r.sec, Code.pull_val,local_jetCode,zero_add]

def raw (u : A.alg.X.Rawˣ) (j : Fin A.dim) : J.E.alg.X.Raw :=
  (J.localCoord u).rawMap (A.coCoords.raw j)

lemma eval_raw (u : A.alg.X.Rawˣ) (j : Fin A.dim) (y : J.E.pt s) :
    y.val.eval (J.raw u j) = J.t u y (A.coBasis s j) := by
  rw [t_eq, coEval_coBasis,← A.coCoords.eval_raw, ← (J.localCoord_local u).eval]
  rfl

variable {u : A.alg.X.Rawˣ}

lemma reg_raw {y : J.E.pt s} (hu : L.RegAt (J.p.pt s y).val.support u.val) (j : Fin A.dim) :
    J.E.alg.X.RegAt y.val.support (J.raw u j) := by
  obtain ⟨U,hy,hU⟩ := hu.exists_regOn
  let V := J.p.alg.hom ⁻¹ᵁ U
  have hy' : y.val.support ∈ V := by
    rwa [← alg_val, Scheme.pt.support_pt] at hy
  refine (J.localCoord_local u).reg ?_ (A.coCoords.regAt_raw _) hy'
  rw [localCoord,map_sub,J.r.sec,Cochain.d_pull,map_sub,sub_eq_zero,
    Code.pull_comp,Code.pull_comp, ← Cochain.d_pull]
  exact (jetFrame_section _ (by rintro _ ⟨x,rfl⟩; exact hU x.property)).symm

lemma raw_base (j : Fin A.dim) (s : (Sp k).pt R) :
    J.E.alg.X.RegAt (0 : J.E.pt s).val.support (J.raw J.a j) :=
  J.reg_raw (by rw [map_zero]; exact J.frame_zero s) j

/-- Derivative of the local coordinate t, at zero, in the chosen
frame near zero. -/
def ret (s : (Sp k).pt R) : J.E.Lie s →ₗ[R] A.Lie s →ₗ[R] R :=
  ((A.coBasis s).constr R).toLinearMap ∘ₗ
    LinearMap.pi (fun j => Lie.eval _ s (J.raw J.a j))

lemma ret_apply (v : J.E.Lie s) (j : Fin A.dim) :
    J.ret s v (A.coBasis s j) = v.tan.raw (J.raw J.a j) :=
  (A.coBasis s).constr_basis R (fun j => v.tan.raw (J.raw J.a j)) j

lemma ret_extend (v : J.E.ratLie) (w : A.ratLie) :
    J.ret s (J.E.extend s v) (A.extend s w) = s.toRingHom (J.ret _ v w) := by
  rw [← (A.coBasis _).sum_repr w]
  simp only [map_sum,map_smulₛₗ,RingHom.id_apply,extend_coBasis,ret_apply,extend_raw,
    smul_eq_mul,map_mul]

lemma ret_i (v : A.coLie.Lie s) : J.ret s (J.i.d s v) = A.coDiff s v := by
  apply (A.coBasis s).ext
  intro j
  have e := DFunLike.congr_fun (J.action J.a 0 v.dualPt) (A.coBasis _ j)
  rw [zero_add, ← dualPt_d, LinearMap.add_apply, coEval_coBasis,
    ← dualPt_zero (G := J.E) (s := s), ← eval_raw, ← eval_raw,
    eval_dualPt,eval_dualPt,A.coCoords.val_dualPt] at e
  rw [ret_apply, coDiff_coBasis]
  have h := congrArg TrivSqZeroExt.snd e
  change ((J.i.d s) v).tan.raw (J.raw J.a j) = 0 + (A.coCoords.lie s) v j at h
  exact h.trans (zero_add _)

lemma ret_ext {v w : J.E.Lie s} (h : J.p.d s v = J.p.d s w)
    (e : J.ret s v = J.ret s w) : v = w := by
  obtain ⟨x,hx⟩ := (J.seq.exact_d s (v-w)).mp (by simp [h])
  have : x = 0 := (A.coDiff s).injective (by rw [← ret_i J,hx,map_sub,e,sub_self,map_zero])
  exact sub_eq_zero.mp (by rw [← hx, this,map_zero])

lemma exists_lift (v : A.Lie s) : ∃ w, J.p.d s w = v ∧ J.ret s w = 0 := by
  obtain ⟨y,rfl⟩ := J.seq.surj_d s v
  exact ⟨y - J.i.d s ((A.coDiff s).symm (J.ret s y)),
    by simp [J.seq.zero_d], by simp [ret_i]⟩

/-- Lift as the kernel of the retraction. -/
def lift (s : (Sp k).pt R) : A.Lie s →ₗ[R] J.E.Lie s where
  toFun v := (J.exists_lift v).choose
  map_add' _ _ := by apply J.ret_ext <;> simp [(J.exists_lift _).choose_spec]
  map_smul' _ _ := by apply J.ret_ext <;> simp [(J.exists_lift _).choose_spec]

@[simp] lemma p_lift (v : A.Lie s) : J.p.d s (J.lift s v) = v :=
  (J.exists_lift v).choose_spec.1

@[simp] lemma ret_lift (v : A.Lie s) : J.ret s (J.lift s v) = 0 :=
  (J.exists_lift v).choose_spec.2

lemma decomp (w : J.E.Lie s) :
    J.lift s (J.p.d s w) + J.i.d s ((A.coDiff s).symm (J.ret s w)) = w := by
  apply J.ret_ext
  · simp [J.seq.zero_d]
  · simp [ret_i]

/-- Alternating pairing on Lie E. -/
def form (s : (Sp k).pt R) : J.E.Lie s →ₗ[R] J.E.Lie s →ₗ[R] R :=
  let g := (J.ret s).flip ∘ₗ J.p.d s
  g - g.flip

lemma form_apply (v w : J.E.Lie s) :
    J.form s v w = J.ret s w (J.p.d s v) - J.ret s v (J.p.d s w) := rfl

lemma form_extend (v w : J.E.ratLie) :
    J.form s (J.E.extend s v) (J.E.extend s w) = s.toRingHom (J.form _ v w) := by
  simp [form_apply,ret_extend]

end JetExtension
end OAI.NumberTheory.Transcendence.AGp
