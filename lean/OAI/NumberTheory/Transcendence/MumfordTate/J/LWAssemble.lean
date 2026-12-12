module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LWSpec
public import OAI.NumberTheory.Transcendence.ACF.Core
import OAI.NumberTheory.Transcendence.ACF.Poly
import OAI.NumberTheory.Transcendence.MumfordTate.J.LWBound
import OAI.NumberTheory.Transcendence.MumfordTate.J.LWExistence

/-! # LW certificate is effectively definable -/

public section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.LW

open ACF Effective MvPolynomial

variable [Logic]

local macro "AT " w:ident g:ident ", " b:term : term =>
  `(Can (ALL ($w:ident : World) ($g:ident : Scene $w), arity $g ⟶ₑ $b))

@[local effect] theorem sd_ratSmall :
    Can (ALL w : World, INPUT b, mapper w (fun x : w.K => ratSmall b x)) := by
  unfold ratSmall
  acf_eff

@[local effect] theorem sd_relPoly :
    Can (ALL w : World, INPUT d r,
      mapper w (fun f : Fin r → Base d w.K => relPoly f)) := by
  unfold relPoly
  acf_eff

@[local effect] theorem sd_vmon :
    AT w Γ, INPUT (d k r : ℕ) (t : Fin d) (j : Rect k r), sd Γ (vmon (K := w.K) t j) := by
  unfold vmon
  acf_eff

@[local effect] theorem sd_vf :
    AT w Γ, INPUT (d : ℕ) (t : Fin d), ALL dt dy g : Poly d w.K,
      sd Γ dt ⟶ₑ sd Γ dy ⟶ₑ sd Γ g ⟶ₑ sd Γ (vf t dt dy g) := by
  eff_intro' w Γ d t dt dy g
  eff_change sd Γ (dt * pderiv (some t) g + dy * pderiv none g)
  acf_eff

@[local effect] theorem sd_vfIt :
    AT w Γ, INPUT (d : ℕ) (t : Fin d) (i : ℕ), ALL dt dy g : Poly d w.K,
      sd Γ dt ⟶ₑ sd Γ dy ⟶ₑ sd Γ g ⟶ₑ sd Γ (vfIt t dt dy i g) := by
  unfold vfIt
  acf_eff

@[local effect] theorem sd_pairing :
    AT w Γ, INPUT (d k r : ℕ) (t : Fin d) (i : ℕ),
      ALL (dt dy : Poly d w.K) (c : Rect k r → Poly d w.K),
      sd Γ dt ⟶ₑ sd Γ dy ⟶ₑ sd Γ c ⟶ₑ sd Γ (pairing t dt dy c i) := by
  unfold pairing
  acf_eff

@[local effect] theorem sd_jetPoint :
    AT w Γ, INPUT (d k r : ℕ) (t : Fin d) (m N : ℕ),
      ALL (dt dy : Poly d w.K) (f : Fin r → Base d w.K)
        (c : Rect k r → Poly d w.K) (x : Var d → w.K),
      sd Γ dt ⟶ₑ sd Γ dy ⟶ₑ sd Γ f ⟶ₑ sd Γ c ⟶ₑ sd Γ x ⟶ₑ
      sd Γ (JetPoint t dt dy f c m N x) := by
  unfold JetPoint
  acf_eff

local macro "CTX " w:ident g:ident i:ident ", " b:term : term =>
  `(AT $w $g, ALL ($i:ident : Type) [Fintype $i] [ERep $i], finData $i ⟶ₑ $b)

@[local effect] theorem sd_project :
    CTX w Γ ι, INPUT d, ALL (a : Var d → ι → w.K) (z : ι → w.K),
      sd Γ a ⟶ₑ sd Γ z ⟶ₑ sd Γ (project a z) := by
  unfold project
  acf_eff

omit [Logic] in
@[local effect] theorem sd_xproj :
    Can (ALL w : World, INPUT d, mapper w (fun x : Var d → w.K => xproj x)) := by
  unfold xproj
  acf_eff

@[local effect] theorem sd_good :
    CTX w Γ ι, INPUT d, ALL (a : Var d → ι → w.K) (exc : Base d w.K) (z : ι → w.K),
      sd Γ a ⟶ₑ sd Γ exc ⟶ₑ sd Γ z ⟶ₑ sd Γ (Good a exc z) := by
  unfold Good
  acf_eff

@[local effect] theorem sd_small :
    CTX w Γ ι, INPUT d b, ALL (Y : Set (ι → w.K)) (a : Var d → ι → w.K),
      sd Γ Y ⟶ₑ sd Γ a ⟶ₑ sd Γ (SmallFibres Y a b) := by
  unfold SmallFibres
  acf_eff

@[local effect] theorem sd_separates :
    CTX w Γ ι, INPUT d,
      ALL (Y : Set (ι → w.K)) (a : Var d → ι → w.K) (exc : Base d w.K),
      sd Γ Y ⟶ₑ sd Γ a ⟶ₑ sd Γ exc ⟶ₑ sd Γ (Separates Y a exc) := by
  unfold Separates
  acf_eff

@[local effect] theorem sd_jetData :
    CTX w Γ ι, INPUT d D r k m e b,
      ALL (Y : Set (ι → w.K)) (a : Var d → ι → w.K) (exc : Base d w.K),
      sd Γ Y ⟶ₑ sd Γ a ⟶ₑ sd Γ exc ⟶ₑ sd Γ (JetData D r k m e b Y a exc) := by
  unfold JetData
  acf_eff

@[local effect] theorem sd_data :
    CTX w Γ ι, INPUT d D r k m e b, ALL Y : Set (ι → w.K),
      sd Γ Y ⟶ₑ sd Γ (Data d D r k m e b Y) := by
  unfold Data
  acf_eff

omit [Logic] in
@[local effect] theorem eff_sized : Eff Sized := by
  unfold Sized slope
  eff

theorem sd_cert :
    CTX w Γ ι, INPUT d h, ALL Y : Set (ι → w.K),
      sd Γ Y ⟶ₑ sd Γ (Cert d h Y) := by
  unfold Cert threshold
  acf_eff

theorem Toolkit.assemblyStep : Toolkit where
  char_zero := cert_exists
  bound := Cert.bound
  sd_cert := by
    eff_intro' ι w Γ Y d h +hY
    eff_apply LW.sd_cert w Γ ι d h Y
    any_goals eff
    eff_apply hY

end OAI.NumberTheory.Transcendence.MumfordTate.J.LW
