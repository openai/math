module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual

/-!
# Translation and invariant differentials on dual numbers
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {G H : AGp S} {R R' : Type}
variable [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
variable {s : S.pt R} {s' : S.pt R'}

abbrev TSpace (x : G.pt s) := G.alg.π.Tangent x.val

def dualTan {x : G.pt s} (v : TSpace x) : G.pt (thick s) :=
  G.mkPt v.dualPt (by rw [v.pt_dualPt, pt.property])

lemma val_dualTan {x : G.pt s} (v : TSpace x) : (dualTan v).val = v.dualPt := rfl

@[simp] lemma dualTan_zero (x : G.pt s) :
    dualTan (0 : TSpace x) = G.liftDual s x :=
  pt.ext Scheme.Hom.Tangent.zero_dualPt

@[simp] lemma dualTan_tan (v : G.Lie s) : dualTan v.tan = v.dualPt := rfl

@[simp] lemma redDual_dualTan {x : G.pt s} (v : TSpace x) :
    G.redDual s (dualTan v) = x :=
  pt.ext v.map_red_dualPt

lemma dualTan_injective (x : G.pt s) : Function.Injective (dualTan (x := x)) :=
  fun _ _ h => Scheme.Hom.Tangent.dualPt_injective (congrArg pt.val h)

/-- Differential at a point; computed from `f.d` below. -/
def Hom.tan (f : G ⟶ H) {x : G.pt s} {y : H.pt s} (h : f.pt s x = y) :
    TSpace x →ₗ[R] TSpace y :=
  f.alg.hom.relD f.alg.over (by rw [alg_val, h])

@[simp] lemma dualTan_tan_apply (f : G ⟶ H) {x : G.pt s} {y : H.pt s}
    (h : f.pt s x = y) (v : TSpace x) :
    dualTan (f.tan h v) = f.pt _ (dualTan v) := by
  apply pt.ext; rw [val_dualTan, Hom.tan, Scheme.Hom.relD_dualPt, ← val_dualTan, alg_val]

theorem translate_aux (x : G.pt s) :
    ∃ l : G.Lie s →ₗ[R] TSpace x, ∀ v,
      dualTan (l v) = G.liftDual s x + v.dualPt := by
  let z := pairPt x (0 : G.pt s)
  let p : TSpace z →ₗ[R] TSpace x := (fst G G).tan (fst_pairPt ..)
  let q : TSpace z →ₗ[R] TSpace (0 : G.pt s) := (snd G G).tan (snd_pairPt ..)
  have bij : Function.Bijective (p.prod q) :=
    Scheme.Hom.bijective_prod_relD (by rw [fst_alg, snd_alg]; exact SFT.prod_pb ..) _ _ _ _
  let e := LinearEquiv.ofBijective _ bij
  let a := copair (𝟙 G) (𝟙 G)
  have ha : a.pt s z = x := by simp [a,z]
  refine ⟨a.tan ha ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.prod 0 (Lie.tanEquiv G s).toLinearMap,
    fun v => ?_⟩
  let w := e.symm (0, v.tan)
  have ew : (p w, q w) = (0, v.tan) := e.apply_symm_apply _
  have hp := congrArg dualTan (show p w = 0 from congrArg Prod.fst ew)
  have hq := congrArg dualTan (show q w = v.tan from congrArg Prod.snd ew)
  simp only [p, q, dualTan_tan_apply, dualTan_zero, dualTan_tan] at hp hq
  change dualTan (a.tan ha w) = _
  rw [dualTan_tan_apply, show a = copair _ _ from rfl, copair_pt, hp, hq]
  rfl

/-- Identify the Lie algebra with the tangent space anywhere, by translation. -/
def translate (x : G.pt s) : G.Lie s ≃ₗ[R] TSpace x where
  __ := (translate_aux x).choose
  invFun v := G.dlog s (dualTan v)
  left_inv v := by simp [(translate_aux x).choose_spec]
  right_inv v := by
    apply dualTan_injective
    change dualTan ((translate_aux x).choose (G.dlog s (dualTan v))) = _
    rw [(translate_aux x).choose_spec, dualPt_dlog, redDual_dualTan, add_sub_cancel]

@[simp] lemma dualTan_translate (x : G.pt s) (v : G.Lie s) :
    dualTan (translate x v) = G.liftDual s x + v.dualPt :=
  (translate_aux x).choose_spec v

lemma symm_translate (x : G.pt s) (v : TSpace x) :
    (translate x).symm v = G.dlog s (dualTan v) := rfl

@[simp] lemma translate_zero_apply (v : G.Lie s) :
    translate 0 v = v.tan := by
  apply dualTan_injective; simp

lemma dualPt_translate (x : G.pt s) (v : G.Lie s) :
    (translate x v).dualPt = (G.liftDual s x + v.dualPt).val :=
  congrArg pt.val (dualTan_translate ..)

lemma eval_liftDual_add (x : G.pt s) (v : G.Lie s) (f : G.alg.X.Raw) :
    (G.liftDual s x + v.dualPt).val.eval f = ⟨x.val.eval f, (translate x v).raw f⟩ := by
  rw [← dualPt_translate, Scheme.Hom.Tangent.eval_dualPt]

@[simp] lemma tan_translate (f : G ⟶ H) {x : G.pt s} {y : H.pt s}
    (h : f.pt s x = y) (v : G.Lie s) :
    f.tan h (translate x v) = translate y (f.d s v) := by
  apply dualTan_injective; simp [h]

lemma translate_d_raw (f : G ⟶ H) (x : G.pt s) (v : G.Lie s) (r : H.alg.X.Raw) :
    (translate (f.pt s x) (f.d s v)).raw r = (translate x v).raw (f.alg.hom.rawMap r) := by
  rw [← tan_translate f rfl, Hom.tan, Scheme.Hom.relD_raw]

omit [IsLocalRing R] [IsLocalRing R'] in
lemma mapCoeff_liftDual (φ : R →+* R') (h : s.map φ = s') (x : G.pt s) :
    G.map (mapCoeff φ) (thick_map φ h) (G.liftDual s x) = G.liftDual s' (G.map φ h x) := by
  apply pt.ext; simp [val_map, val_liftDual, mapCoeff_comp_algebraMap]

lemma translate_lieMap (φ : R →+* R') (h : s.map φ = s') (x : G.pt s) (v : G.Lie s) :
    translate (G.map φ h x) (G.lieMap φ h v) = G.alg.π.tangentMap φ (val_map _ _ _).symm
      (translate x v) := by
  apply Scheme.Hom.Tangent.dualPt_injective
  rw [dualPt_translate, dualPt_lieMap, ← mapCoeff_liftDual, ← map_add, val_map,
    Scheme.Hom.tangentMap_dualPt, dualPt_translate]

lemma translate_lieMap_raw (φ : R →+* R') (h : s.map φ = s') (x : G.pt s) (v : G.Lie s)
    (r : G.alg.X.Raw) (hr : G.alg.X.RegAt x.val.support r) :
    (translate (G.map φ h x) (G.lieMap φ h v)).raw r = φ ((translate x v).raw r) := by
  rw [translate_lieMap, Scheme.Hom.tangentMap_raw_of_reg _ _ _ _ hr]

namespace Cart
variable {u : S ⟶ T} {G' : AGp T} {t : T.pt R} (a : Cart u G G') (e : u.pt s = t)

omit [IsLocalRing R] in
lemma pt_liftDual (x : G.pt s) :
    a.pt (thick_pt e) (G.liftDual s x) = G'.liftDual t (a.pt e x) :=
  a.pt_map ..

lemma translate_d (x : G.pt s) (v : G.Lie s) :
    translate (a.pt e x) (a.d e v) =
      a.alg.hom.dPt u a.alg.over (a.pt_val e x).symm (translate x v) := by
  apply Scheme.Hom.Tangent.dualPt_injective
  rw [dualPt_translate, dualPt_d, ← pt_liftDual, ← map_add, pt_val,
    Scheme.Hom.dPt_dualPt, dualPt_translate]

lemma translate_d_raw (x : G.pt s) (v : G.Lie s) (r : G'.alg.X.Raw) :
    (translate (a.pt e x) (a.d e v)).raw r = (translate x v).raw (a.alg.hom.rawMap r) := by
  rw [translate_d, Scheme.Hom.dPt_raw]

end Cart

def derivRaw (x : G.pt s) (r : G.alg.X.Raw) : G.Lie s →ₗ[R] R where
  toFun v := (translate x v).raw r
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

@[simp] lemma derivRaw_apply (x : G.pt s) (r : G.alg.X.Raw) (v : G.Lie s) :
    derivRaw x r v = (translate x v).raw r := rfl

@[simp] lemma derivRaw_zero (r : G.alg.X.Raw) :
    derivRaw (0 : G.pt s) r = Lie.eval G s r :=
  LinearMap.ext fun _ => by simp

end OAI.NumberTheory.Transcendence.AGp
