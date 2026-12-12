module

public import OAI.NumberTheory.Transcendence.Geo.Log.Hollow
public import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Contract

/-!
# Differential on hollow cone forms and their twists
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open Wedge

namespace Diff
variable {R : Type*} [CommRing R] {P : Prelog R} (D : Diff P)

def dw (p : ℕ) : Wedge R p D.Omega →+ Wedge R (p+1) D.Omega :=
  (D.wedgePiece _).symm.toLinearMap.toAddMonoidHom.comp
    ((D.cdga.diff (show (p:ℤ)+1 = (↑(p+1 : ℕ) : ℤ) by omega)).comp
      (D.wedgePiece p).toLinearMap.toAddMonoidHom)

variable {p : ℕ}

def wval : Wedge R p D.Omega →ₗ[R] D.Forms := Wedge.val

lemma wval_prepend (x) (v : Wedge R p D.Omega) :
    D.wval (prepend p x v) = D.ι x * D.wval v :=
  Wedge.val_prepend ..

lemma piece_dw (v) :
    D.wedgePiece _ (D.dw p v) =
      D.cdga.diff (by omega) (D.wedgePiece p v) :=
  LinearEquiv.apply_symm_apply _ _

lemma wval_dw (v) :
    D.wval (D.dw p v) = D.cdga.d (D.wval v) :=
  by have := congrArg (fun w => (w : D.cdga.Piece (↑(p+1 : ℕ))).val) (D.piece_dw v); exact this

lemma wval_injective : Function.Injective (D.wval (p := p)) := Wedge.val_injective

lemma dw_dx (a : R) (v : Wedge R p D.Omega) :
    D.dw _ (prepend p (D.dx a) v) = - prepend _ (D.dx a) (D.dw p v) := by
  apply D.wval_injective
  rw [wval_dw, map_neg,wval_prepend,wval_prepend,wval_dw,ι_dx,CDGA.d_mul,d_Dx,
    sign_Dx,zero_mul,zero_add,neg_mul]

lemma dw_dlog (m) (v : Wedge R p D.Omega) :
    D.dw _ (prepend p (D.dlog m) v) = - prepend _ (D.dlog m) (D.dw p v) := by
  apply D.wval_injective
  rw [wval_dw, map_neg,wval_prepend,wval_prepend,wval_dw,ι_dlog,CDGA.d_mul,d_Dlog,
    sign_Dlog,zero_mul,zero_add,neg_mul]

lemma dw_smul (a : R) (v : Wedge R p D.Omega) :
    D.dw p (a • v) = prepend p (D.dx a) v + a • D.dw p v := by
  apply D.wval_injective
  rw [wval_dw, map_smul,d_smul,map_add,map_smul,wval_prepend,ι_dx,wval_dw]

lemma Allows.dw_map {S : Type*} [CommRing S] {Q : Prelog S}
    {D : Diff P} {E : Diff Q} {f : R →+* S} {φ : P.Hom Q f}
    (h : D.Allows E φ) (v) :
    E.dw p (Wedge.mapₛₗ p h.omegaMap v) =
      Wedge.mapₛₗ _ h.omegaMap (D.dw p v) := by
  apply (E.wedgePiece _).injective
  rw [piece_dw, ← h.pieceMap_wedgePiece, ← h.pieceMap_wedgePiece, piece_dw]
  ext; exact (h.map.map_d (D.wval v)).symm

lemma dw_dw (v : Wedge R p D.Omega) : D.dw _ (D.dw p v) = 0 :=
  D.wval_injective (by rw [wval_dw, wval_dw, CDGA.d_d, map_zero])
end Diff

lemma DiffSh.map_dw {S : Site} {R : RingSh S} {P : PrelogSh R} (D : DiffSh P) (p : ℕ) :
    (D.omega.exterior p).sheets.Map (D.omega.exterior (p+1)).sheets
      (fun x => (D.stalk x).dw p) := by
  intro U s hs
  have hw := (D.exteriorPiece p).good hs
  have hd : (D.piece (↑(p+1 : ℕ))).sheets.Good (U := U)
      (fun x i => (D.stalk x).cdga.diff (by omega) ((D.stalk x).wedgePiece p (s x i))) :=
    D.cdga.map_d hw
  exact (D.exteriorPiece (p+1)).symm.good hd

namespace Hollow

open AlgebraicGeometry

variable {S : Scheme.{0}} (X : SFT S) (L : X.X.Line) (x : X.X)

abbrev W (p : ℕ) := Wedge (X.X.𝒪 x) p (cone X L x)

def D (p : ℕ) (t : ℤ) : W X L x p →+ W X L x (p+1) :=
  (cd X L x).dw p + t • (prepend p (θ X L x)).toAddMonoidHom

variable {p : ℕ}

lemma D_apply (t : ℤ) (v : W X L x p) :
    D X L x p t v = (show W X L x (p+1) from (cd X L x).dw p v) + t • prepend p (θ X L x) v := rfl

lemma dw_inc (v : Wedge (X.X.𝒪 x) p (omega X x)) :
    (cd X L x).dw p (Wedge.map p (inc X L x) v) =
      Wedge.map _ (inc X L x) ((od X x).dw p v) := by
  rw [← mapₛₗ_eq_map, ← mapₛₗ_eq_map]
  exact (allows X L x).dw_map v

lemma cartan (t : ℤ) (v : Wedge (X.X.𝒪 x) (p+1) (omega X x)) :
    contract (p+1) (proj X L x) (D X L x (p+1) t (Wedge.map (p+1) (inc X L x) v)) =
      t • Wedge.map (p+1) (inc X L x) v := by
  have h : (proj X L x).comp (inc X L x) = 0 := LinearMap.ext fun w => proj_inc X L x w
  rw [D_apply,dw_inc,map_add,map_zsmul,contract_prepend,contract_map,contract_map,
    show proj X L x (θ X L x) = 1 from η_θ .., one_smul,h]
  simp

lemma D_step (t : ℤ) (a : X.X.𝒪 x) (v : W X L x p) :
    D X L x p (t+1) (a • v) =
      prepend p (δ X L x a) v + a • D X L x p t v := by
  rw [D_apply,D_apply,Diff.dw_smul, map_smul,add_smul,one_smul,
    smul_comm t,smul_add,Hollow.δ,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply]
  let dCoeff : W X L x (p+1) := prepend p (show cone X L x from (cd X L x).dx a) v
  let dForm : W X L x (p+1) := a • (show W X L x (p+1) from (cd X L x).dw p v)
  let thetaTerm : W X L x (p+1) := a • prepend p (θ X L x) v
  let scaledTheta : W X L x (p+1) := a • t • prepend p (θ X L x) v
  change dCoeff + dForm + (scaledTheta + thetaTerm) =
    dCoeff + thetaTerm + (dForm + scaledTheta)
  abel

lemma D_D (t : ℤ) (v : W X L x p) :
    D X L x (p+1) t (D X L x p t v) = 0 := by
  rw [D_apply,D_apply,map_add,map_zsmul,Diff.dw_dw,θ,Diff.dw_dlog,map_add,
    map_zsmul,prepend_sq,smul_zero,add_zero,zero_add,smul_neg,neg_add_cancel]

lemma anti (t : ℤ) (a : X.X.𝒪 x) (v : W X L x p) :
    prepend _ (δ X L x a) (D X L x p t v) =
      - D X L x (p+1) (t+1) (prepend p (δ X L x a) v) := by
  have h := D_D X L x (t+1) (a • v)
  rw [D_step,map_add,D_step,D_D,smul_zero,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

lemma frame (u : (X.X.𝒪 x)ˣ) (t : ℤ) (v : W X L x p) :
    D X L x p t ((u ^ t).val • v) =
      (u ^ t).val • ((show W X L x (p+1) from (cd X L x).dw p v) + t • prepend p (localTheta X L x u) v) := by
  let P (n : ℤ) := D X L x p n ((u ^ n).val • v) =
    (u ^ n).val • ((show W X L x (p+1) from (cd X L x).dw p v) + n • prepend p (localTheta X L x u) v)
  have step (n) : P (n+1) ↔ P n := by
    dsimp [P]
    have hu : Function.Injective (fun z : W X L x (p+1) => u.val • z) :=
      MulAction.injective u
    rw [show u ^ (n+1) = u * u ^ n by rw [zpow_add, zpow_one, mul_comm],
      Units.val_mul,mul_smul,mul_smul,D_step,δ_unit,map_smul (prepend p),LinearMap.smul_apply,
      map_smul, ← smul_add, hu.eq_iff,
      add_smul,one_smul, ← add_assoc,smul_add, add_comm _ (D X L x p n _),add_left_inj]
  change P t
  induction t using Int.inductionOn' (b := 0) with
  | zero => simp [P,D_apply]
  | succ n _ ih => exact (step n).mpr ih
  | pred n _ ih => exact (step _).mp (by rwa [sub_add_cancel])
lemma unframe (u : (X.X.𝒪 x)ˣ) (t : ℤ) (v : W X L x p) :
    (show W X L x (p+1) from (cd X L x).dw p ((u ^ t)⁻¹.val • v)) +
      t • prepend p (localTheta X L x u) ((u ^ t)⁻¹.val • v) =
      (u ^ t)⁻¹.val • D X L x p t v := by
  apply MulAction.injective (u ^ t)
  dsimp only
  rw [Units.smul_def, Units.smul_def, ← frame]
  simp only [← mul_smul, Units.mul_inv,one_smul]

abbrev piece (p : ℕ) (t : ℤ) : ModSh X.X.𝒪 :=
  ((cone X L).exterior p).twist (L ^ t)

def d (p : ℕ) (t : ℤ) :
    (piece X L p t).ab.Hom (piece X L (p+1) t).ab where
  app x := D X L x p t
  map := Sheets.map_of_regAt (by
    intro x s hs
    obtain ⟨u,hu⟩ := L.exists_frame x
    have h := (hu.zpow t).twist_iff.mp hs
    have ht := regAt_localTheta X L x hu
    refine (hu.zpow t).twist_iff.mpr ((((diff X L).map_dw p).regAt h).add
      ((((cone X L).wedgeLeft p).good.regAt ht h).zsmul t) |>.congr ?_)
    refine Filter.Eventually.of_forall fun y => ?_
    have e := unframe X L y (unitAt y u) t (s y)
    rw [← map_zpow, ← map_inv] at e
    exact e)
lemma cone_vb {n} (h : (omega X).VBOfRank n) : (cone X L).VBOfRank (n+1) := by
  intro x
  obtain ⟨u,hu⟩ := L.exists_frame x
  let θu (y : X.X) := localTheta X L y (unitAt y u)
  let A := X.X.𝒪.self
  refine (h.prod X.X.𝒪.vbOfRank_self x).of_bijective
    (f := fun y => (inc X L y).coprod
      (LinearMap.toSpanSingleton (X.X.𝒪 y) _ (θu y))) ?_ ?_
  · refine (regAt_localTheta X L x hu).eventually.mono ?_
    intro y hy s hs
    have hb : X.X.𝒪.RegAt y (fun z => (s z).2) := ((omega X).snd A).regAt hs
    exact ((inc X L).regAt (((omega X).fst A).regAt hs)).add (hb.smul hy)
  refine Filter.Eventually.of_forall fun y => ?_
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨a,b⟩ h
    change X.X.𝒪 y at b
    change inc X L y a + b • θu y = 0 at h
    have hb := congrArg (proj X L y) h
    dsimp [θu] at hb
    rw [map_zero,map_add,map_smul,proj_inc,proj_localTheta,zero_add,
      smul_eq_mul,mul_one] at hb
    subst b
    rw [zero_smul,add_zero] at h
    exact Prod.ext (inc_inj X L y (h.trans (map_zero _).symm)) rfl
  intro v
  obtain ⟨a,ha⟩ := (proj_exact X L y (v - proj X L y v • θu y)).mp (by
    simp [θu,proj_localTheta])
  exact ⟨(a,_), (eq_sub_iff_add_eq.mp ha)⟩
end Hollow
end OAI.NumberTheory.Transcendence
