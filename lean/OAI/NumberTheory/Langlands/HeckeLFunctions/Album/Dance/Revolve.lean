module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Descend

/-!
# Signed reality on the quotient

Here `jTurn` is the induced map of stack cohomologies, and
`jTurn_swing` computes it exactly on top pieces.
Hence this action agrees with the one used for positivity on
quotients (including in particular when identifying the conjugate
of a unitary representation with the dual).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P : Permission G.Z}

open Harmonic PTensor CompactlySupported
variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}
variable {Γ : Type} [Group Γ]
  (r : A.Dance P Γ)

variable (N : Cutoff)

open scoped ComplexConjugate

variable {E F : Twist Γ}

/-- Equivariant conjugate-linear map on coefficients. -/
structure Flip (E F : Twist Γ) where
  map : E →SL[starRingEnd ℂ] F
  eqv (g x) : map (E.act g x) = F.act g (map x)

variable (q : Flip E F)

def Flip.arg : (F →L[ℂ] ℂ) →ₗ⋆[ℂ] (E →L[ℂ] ℂ) where
  toFun l :=
    { toFun x := conj (l (q.map x))
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      cont := by fun_prop }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma Flip.arg_apply (l x) : q.arg l x = conj (l (q.map x)) := rfl

lemma Flip.arg_act (l : F →L[ℂ] ℂ) (g) :
    q.arg (l.comp (F.act g)) = (q.arg l).comp (E.act g) := by
  ext; simp [arg_apply,q.eqv]

def Flip.twist {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (f : X →ₗ⋆[ℂ] Y) : TwistBy E X →ₗ⋆[ℂ] TwistBy F Y where
  toFun x := f.comp (x.comp q.arg)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

section

variable (R : Round Γ) (j : Arena.SHom (starRingEnd ℂ) R.ring R.ring)

lemma slice_flip (x l) :
    leftSlice l (map q.map j.L x) = j (leftSlice (q.arg l) x) := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp [Flip.arg_apply,map_smulₛₗ]

def pieceFlip (hj : ∀ g x, j (R.pull g x) = R.pull g (j x)) (i) :
    R.piece E i →SL[starRingEnd ℂ] R.piece F i :=
  (map q.map j.L).restrict fun x hx => by
    refine ⟨(j.pres.twist q.map) hx.1,(R.mem_fixed ..).mpr fun g l => ?_⟩
    rw [slice_flip,slice_flip,q.arg_act,← hj, ((R.mem_fixed ..).mp hx.2)]

end

def jBase (i) : r.Bg N E i →SL[starRingEnd ℂ] r.Bg N F i :=
  pieceFlip q (r.base N) (H.jB ..) (fun _ _ => H.jB_pull ..) i

lemma jBase_slice (i x l) :
    leftSlice l (r.jBase N q i x).val = H.jB N P.n (leftSlice (q.arg l) x.val) :=
  slice_flip q (r.base N) _ _ _

def jOut (i) : r.Out E i →SL[starRingEnd ℂ] r.Out F i :=
  pieceFlip q r.model (H.jR ..) (fun _ _ => H.jR_pull ..) i

lemma jOut_val (i x) :
    (r.jOut q i x).val = map q.map (H.jR P.n).L x.val := rfl

lemma jOut_slice (i x l) :
    leftSlice l (r.jOut q i x).val = H.jR P.n (leftSlice (q.arg l) x.val) :=
  slice_flip q r.model _ _ _

lemma present_jBase (i x) :
    r.present N F i (r.jBase N q i x) = r.jOut q i (r.present N E i x) := by
  refine Subtype.ext (leftSlice_ext fun l => ?_)
  rw [present_slice,jBase_slice,jOut_slice,present_slice,H.toR_j]

variable [G.DivPull] [HaveOmega k]

def jCoeff : Semi (starRingEnd ℂ) (r.W N E) (r.W N F) 0 where
  app X := q.twist ((H.jMap (A.trial P) N).app (r.up X))
  degree X := .of_scale fun _ _ => LinearMap.ext fun _ =>
    ((H.jMap _ _).degree _).scale _ _
  comm _ _ := LinearMap.ext fun _ => (H.jMap _ _).comm _ _
  natural {X Y} v x := by
    refine LinearMap.ext fun l => ?_
    let g := r.deck.tag v
    let J := H.jMap (A.trial P) N
    let D := (A.act N).map (r.hop v)
    change D (J.app _ (x (q.arg (l.comp (F.act g))))) =
      J.app _ (D (x ((q.arg l).comp (E.act g))))
    rw [q.arg_act]
    exact act_j ..

lemma jCoeff_app (X x l) :
    (r.jCoeff N q).app X x l = (H.jMap _ _).app _ (x (q.arg l)) := rfl

lemma jCoeff_internal (X) :
    (((A.band N).internal r E).gr X).SDegree (((A.band N).internal r F).gr X) 0
      ((r.jCoeff N q).app X) :=
  .of_scale fun _ _ => LinearMap.ext fun _ =>
    (H.jBridge ..).internal.scale _ _

lemma jCoeff_sq (u : Flip F E) (h : Function.LeftInverse u.map q.map) (X x) :
    (r.jCoeff N u).app X ((r.jCoeff N q).app X x) =
      (((A.band N).internal r E).gr X).scale (-1) x := by
  refine LinearMap.ext fun l => ?_
  have : q.arg (u.arg l) = l := by ext; simp [Flip.arg_apply,h _]
  rw [jCoeff_app,jCoeff_app,this]
  exact H.jMap_sq ..

def jTurn : r.Total N E →ₗ⋆[ℂ] r.Total N F :=
  Hyper.H.semi (atScalars _) (r.jCoeff N q)

lemma jTurn_class (w : Whole (A.D P).J) (i x) :
    r.jTurn N q (r.bgClass N E w i x) =
      r.bgClass N F w i (r.jBase N q i x) := by
  rw [bgClass_eq,bgClass_eq]
  refine Hyper.H.semi_cls _ _ _ _ (zero_add _) fun X t => LinearMap.ext fun l => ?_
  rw [bgCycle_app,jBase_slice,jCoeff_app,bgCycle_app,map_smulₛₗ]
  exact congrArg (conj t.down • ·) (((H.jBridge ..).base _).symm)

theorem jTurn_swing (p : A.Plays d₀ d) (i x) :
    r.jTurn N q (r.swing N E p i x) = r.swing N F p i (r.jOut q i x) := by
  obtain ⟨x,rfl⟩ := (r.quotient N E p.presented i).surjective x
  rw [← present_jBase,swing_present,swing_present,jTurn_class]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance
