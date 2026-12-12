module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOp
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtCross

/-!
# Étale jump as twisted period comparison

For any automorphism of ℂ taking s to t (arbitrary embeddings of the
field k), étale transport intertwines gauges up to the specified period
jump. More precisely, exhibit a `Gauge` comparing these operations.

Code adapts `MumfordTate.Realization.EtFibers`, `EtCross`, `EtOp`, and
`MumfordTate.Spec.Transport`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Module Matrix

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
open Groups Cell MumfordTate Arith.Local

variable {k : Type} [Field k] {s t : k →+* ℂ} {X Y : Cell (SchFT k)}
variable {σ : GalC} (p : Nat.Primes)
variable {i j d : ℤ}
variable {l m n : Type} [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m]
  [DecidableEq n] [Fintype n]

lemma source (h : ∀ x, σ (s x) = t x) :
    (Sp.map t).pt (Sp.pt σ.symm.toRingHom) = Sp.pt s := by
  rw [Sp.map_pt, Sp.toRingHom_pt]
  refine congrArg Sp.pt (RingHom.ext fun x => ?_)
  change σ.symm (t x) = _
  rw [← h, σ.symm_apply_apply]

lemma target (t : k →+* ℂ) :
    (Sp.map t).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt t := by
  rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]

/-- p-adic comparison matrix. -/
def relay (h : ∀ x, σ (s x) = t x) (a : X.BBasis s i n) (b : X.BBasis t i n) : GL n ℚ_[p] :=
  glBetween ℚ_[p]
    (fun j => (X.bc (Sp.map t)).etLift p i (source h) (a j))
    (fun j => (X.bc (Sp.map t)).etLift p i (target t) (b j))

/-- Its complex value. -/
abbrev signal (h : ∀ x, σ (s x) = t x) (a : X.BBasis s i n) (b : X.BBasis t i n) : GL n ℂ :=
  GeneralLinearGroup.map (stdEmb p) (relay p h a b)

variable [ArtinKit]

lemma expresses_std (h : ∀ x, σ (s x) = t x) (a : X.BBasis s i n) (b : X.BBasis t i n) :
    Expresses (relay p h a b).val
      (fun j => (X.bc (Sp.map t)).etLift p i (source h) (a j))
      (fun j => (X.bc (Sp.map t)).etLift p i (target t) (b j)) :=
  FormsBasis.expresses
    (a.formsBasis.map_bc ((X.isCart_bc _).isBC_etLift ..))
    (b.formsBasis.map_bc ((X.isCart_bc _).isBC_etLift ..))

lemma expresses (h : ∀ x, σ (s x) = t x)
    {Z : Cell (SchFT ℂ)} (f : Along Z X (Sp.map t))
    (a : X.BBasis s i n) (b : X.BBasis t i n) :
    Expresses (relay p h a b).val
      (fun j => f.etLift p i (source h) (a j))
      (fun j => f.etLift p i (target t) (b j)) := by
  rw [← f.bc_fac]
  simp_rw [Along.etLift_lcomp]
  exact (expresses_std p h a b).map _

lemma relay_eq_etTrans (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    (h : ∀ x, σ (s x) = t x) (a : X.BBasis s i n) (b : X.BBasis t i n) :
    relay p h a b = X.etTrans p (galCRes σ) a b := by
  let τ := galCRes σ
  have hτ (x : k) : τ (hs.lift x) = ht.lift x :=
    Subtype.ext ((galCRes_coe σ _).trans (h x))
  have u := qbarPtAt_lift hs ht hτ
  let ι := algebraMap qbar ℂ
  have e : (Sp.map ι).pt (Sp.pt σ.symm.toRingHom) = qbarPtAt τ := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    refine congrArg Sp.pt (RingHom.ext fun x => σ.injective ?_)
    change σ (σ.symm (x : ℂ)) = σ ((τ.symm x : qbar) : ℂ)
    rw [← galCRes_coe σ (τ.symm x)]
    change _ = (τ (τ.symm x) : ℂ)
    rw [σ.apply_symm_apply, τ.apply_symm_apply]
  have v : Sp.map ι ≫ Sp.map ht.lift = Sp.map t := by rw [← Sp.map_comp, ht.comp_lift]
  let g := X.bc (Sp.map ht.lift)
  let f := (X.bch (Sp.map ht.lift)).bc (Sp.map ι)
  have H := (g.expresses_etTrans p u ht.pt_lift a b).map (f.pullET p i)
  simp_rw [Along.pullET_etLift f g v p i e u,
    Along.pullET_etLift f g v p i (target ι) ht.pt_lift] at H
  exact Units.ext <| (expresses p h (f.comp' g _ v) a b).unique H
    (b.formsBasis.map_bc ((((X.bch _).isCart_bc _).comp' (X.isCart_bc _) _ v).isBC_etLift ..)).linearIndependent

lemma signal_pull {L : Type} [Field L] {Y : Cell (SchFT L)} {u : k →+* L}
    (f : Along Y X (Sp.map u)) {s' t' : L →+* ℂ}
    (h : ∀ x, σ (s x) = t x) (h' : ∀ x, σ (s' x) = t' x)
    (gs : s'.comp u = s) (gt : t'.comp u = t)
    (a : X.BBasis s i m) (b : Y.BBasis s' i n)
    (a' : X.BBasis t i m) (b' : Y.BBasis t' i n) :
    f.pullMat gt a' b' * (signal p h a a').val =
      (signal p h' b b').val * f.pullMat gs a b := by
  let g := Y.bc (Sp.map t')
  have c : Sp.map t' ≫ Sp.map u = Sp.map t := by rw [← Sp.map_comp, gt]
  have hf := expresses p h (g.comp' f _ c) a a'
  simp_rw [Along.etLift_comp' g f c p i (source h') (Geo.hol_pt_comp gs),
    Along.etLift_comp' g f c p i (target t') (Geo.hol_pt_comp gt)] at hf
  exact etTransC_stdEmb (hf.square (expresses_std p h' b b')
    ((Expresses.toMatrix a b _).mapₛₗ _)
    ((Expresses.toMatrix a' b' _).mapₛₗ _)
    (b'.formsBasis.map_bc ((Y.isCart_bc _).isBC_etLift ..)).linearIndependent).symm

lemma signal_shift (e : d+j=i)
    (h : ∀ x, σ (s x) = t x)
    (a : (X.shift d).BBasis s i m) (b : X.BBasis s j n)
    (a' : (X.shift d).BBasis t i m) (b' : X.BBasis t j n) :
    shiftMat t e a' b' * (signal p h a a').val =
      (signal p h b b').val * shiftMat s e a b := by
  let g := X.bc (Sp.map t)
  have hf := (expresses p h (g.shift d) a a').map
    ((X.bch _).shiftETX (SFT.forget _) p e).toLinearMap
  simp only [LinearEquiv.coe_coe, Along.shiftETX_etLift] at hf
  exact etTransC_stdEmb (hf.square (expresses_std p h b b')
    ((Expresses.toMatrix a b _).mapₛₗ _)
    ((Expresses.toMatrix a' b' _).mapₛₗ _)
    (b'.formsBasis.map_bc ((X.isCart_bc _).isBC_etLift ..)).linearIndependent).symm

lemma signal_cross (e : i+j=d)
    (h : ∀ x, σ (s x) = t x)
    (a : X.BBasis s i l) (b : Y.BBasis s j m) (c : (X ⊗ Y).BBasis s d n)
    (a' : X.BBasis t i l) (b' : Y.BBasis t j m) (c' : (X ⊗ Y).BBasis t d n) :
    crossMat t e a' b' c' * (glTens (signal p h a a', signal p h b b')).val =
      (signal p h c c').val * crossMat s e a b c := by
  have w := (expresses_std p h a a').pair (expresses_std p h b b') (crossET p e)
  simp only [← Along.etLift_crossB] at w
  unfold signal
  rw [← map_glTens]
  exact etTransC_stdEmb (w.square (expresses p h ((X.bc _).prod (Y.bc _)) c c')
    ((Expresses.toMatrix_lift a b c _).mapₛₗ _)
    ((Expresses.toMatrix_lift a' b' c' _).mapₛₗ _)
    (c'.formsBasis.map_bc
      (((X.isCart_bc _).prod (Y.isCart_bc _)).isBC_etLift ..)).linearIndependent).symm

omit [ArtinKit] in
private lemma matrix
    {P P' S : GL m ℂ} {Q Q' T : GL n ℂ}
    {A : Matrix n m k} {B : Matrix n m ℚ} {C : Matrix n m ℂ}
    (h : ∀ x, σ (s x) = t x)
    (a : A.map s * P.val = Q.val * B.map (algebraMap ℚ ℂ))
    (a' : A.map t * P'.val = Q'.val * C)
    (b : C * S.val = T.val * B.map (algebraMap ℚ ℂ)) :
    B.map (algebraMap ℚ ℂ) * ((twist σ P)⁻¹ * P' * S).val =
      ((twist σ Q)⁻¹ * Q' * T).val * B.map (algebraMap ℚ ℂ) := by
  have u : A.map t * (twist σ P).val = (twist σ Q).val * B.map (algebraMap ℚ ℂ) := by
    have z := congrArg (fun M => M.map σ.toRingHom) a
    rw [Matrix.map_mul, Matrix.map_mul,
      show (A.map s).map σ.toRingHom = A.map t from ext fun _ _ => h _,
      show (B.map (algebraMap ℚ ℂ)).map σ.toRingHom = B.map (algebraMap ℚ ℂ) by ext; simp] at z
    exact z
  have v := congrArg (fun M => ((twist σ Q)⁻¹).val * M * ((twist σ P)⁻¹).val) u
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ (twist σ P).val, Units.mul_inv, Matrix.mul_one,
    ← Matrix.mul_assoc _ (twist σ Q).val, Units.inv_mul, Matrix.one_mul] at v
  simp only [Units.val_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← v, Matrix.mul_assoc _ _ P'.val,
    a', Matrix.mul_assoc, Matrix.mul_assoc, b]
  simp only [Matrix.mul_assoc]

abbrev pulse (h : ∀ x, σ (s x) = t x) (a : X.Frames s i n) (a' : X.Frames t i n) :=
  (twist σ a.period)⁻¹ * a'.period * signal p h a.b a'.b

variable [Geo.Comparison]

lemma pulse_pull {L : Type} [Field L] {Y : Cell (SchFT L)} {u : k →+* L}
    (f : Along Y X (Sp.map u)) {s' t' : L →+* ℂ}
    (h : ∀ x, σ (s x) = t x) (h' : ∀ x, σ (s' x) = t' x)
    (gs : s'.comp u = s) (gt : t'.comp u = t)
    (a : X.Frames s i m) (b : Y.Frames s' i n)
    (a' : X.Frames t i m) (b' : Y.Frames t' i n)
    (ha : a.d = a'.d) (hb : b.d = b'.d) :
    f.pullMat gs a.b b.b * (pulse p h a a').val =
      (pulse p h' b b').val * f.pullMat gs a.b b.b :=
  let z := Frames.period_along f gs a b
  matrix h' (by rw [ha, hb] at z; exact z) (Frames.period_along f gt a' b')
    (signal_pull p f h h' gs gt ..)

abbrev targetMap (σ : GalC) (s : k →+* ℂ) := σ.toRingHom.comp s

abbrev other (σ : GalC) (a : X.Frames s i n) :=
  Frames.ofD (targetMap σ s) a.d

def pulseOp (σ : GalC) : FrameOp where
  mat a := pulse p (σ := σ) (fun _ => rfl) a (other σ a)

lemma natural (σ : GalC) : (pulseOp p σ).Natural ⊤ where
  along _ f h a b := pulse_pull p f _ _ h
    (by rw [targetMap, targetMap, RingHom.comp_assoc, h]) a b _ _ rfl rfl
  shift _ h a b :=
    matrix (σ := σ) (fun _ => rfl) (Frames.period_shift h a b)
      (Frames.period_shift h (other σ a) (other σ b)) (signal_shift p h ..)
  cross _ h a b c := by
    have z := matrix (σ := σ) (t := targetMap σ _) (fun _ => rfl)
      (Frames.period_cross h a b c)
      (Frames.period_cross h (other σ a) (other σ b) (other σ c))
      (signal_cross p h (σ := σ) (fun _ => rfl) ..)
    rw [twist_glTens, ← map_inv, ← map_mul, ← map_mul] at z
    exact z

abbrev relayGauge (s : k →+* ℂ) (σ : GalC) : Gauge s :=
  FrameOp.gauge s (pulseOp p σ)

lemma signal_gauge [EmptyNatural] (h : ∀ x, σ (s x) = t x)
    (a : X.Frames s i n) (b : X.Frames t i n) (hd : a.d = b.d) :
    signal p h a.b b.b =
      b.period⁻¹ * twist σ a.period * (relayGauge p s σ).gl X i a.b := by
  have : targetMap σ s = t := DFunLike.ext _ _ h
  subst t
  have idm : pullMat s (𝟙 X) a.b a.b = 1 := by
    simp [pullMat, LinearMap.toMatrixOver]
  have z := pulse_pull p ((Along.vert (𝟙 X)).cast (Sp.map_id).symm)
    h h (RingHom.comp_id _) (RingHom.comp_id _) a a (other σ a) b rfl hd
  rw [Along.pullMat_vert, idm, mul_one, one_mul] at z
  rw [relayGauge, (natural p σ).gl .top a,
    show (pulseOp p σ).mat a = pulse p h a b from Units.ext z]
  unfold pulse
  group

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
