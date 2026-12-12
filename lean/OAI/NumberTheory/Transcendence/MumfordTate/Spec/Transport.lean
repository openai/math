module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Statement
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-!
# Galois action at any field embedding: formulas
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module Matrix

namespace OAI.NumberTheory.Transcendence.Cell
open MumfordTate MumfordTate.Spec Groups

variable [ArtinKit]
variable {K : Type} [Field K] {s : K →+* ℂ} {X : Cell (SchFT K)}
variable {i : ℤ} {n : Type} [DecidableEq n] [Fintype n] (r : X.Frames s i n)
variable (p : Nat.Primes) (σ : GalAt s)

lemma Frames.expresses_etAt :
    Expresses (r.etAt p σ).val
      (fun j => (X.bc (Sp.map s)).etLift p i (galAt_place σ⁻¹) (r.b j))
      (fun j => (X.bc (Sp.map s)).etLift p i (galAt_place 1) (r.b j)) :=
  FormsBasis.expresses
    (r.b.formsBasis.map_bc ((X.isCart_bc _).isBC_etLift ..))
    (r.b.formsBasis.map_bc ((X.isCart_bc _).isBC_etLift ..))

variable {L : Type} [Field L] [IsAlgClosed L]
variable {Y : Cell (SchFT L)} {u : Sp L ⟶ Sp K}
variable {t t' : L →+* ℂ}


lemma Along.expresses_etAt (f : Y.Along X u)
    (h : u.pt (Sp.pt t) = Sp.pt s)
    (h' : u.pt (Sp.pt t') = Sp.pt s)
    (e : ∀ a, σ.val (t a) = t' a) :
    Expresses (r.etAt p σ).val
      (fun j => f.etLift p i h (r.b j))
      (fun j => f.etLift p i h' (r.b j)) := by
  have he : Sp.map t' ≫ u = Sp.map s :=
    congrArg Scheme.pt.hom h'
  have ht :
      (Sp.map t').pt (Sp.pt σ.val.symm.toRingHom) = Sp.pt t := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    refine congrArg Sp.pt (RingHom.ext fun a => ?_)
    change σ.val.symm (t' a) = _
    rw [← e, σ.val.symm_apply_apply]
  have ht' :
      (Sp.map t').pt (Sp.pt (RingHom.id ℂ)) = Sp.pt t' := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  apply Expresses.of_mapₛₗ
    ((Y.isCart_bc (Sp.map t')).bijective_pullET_of_arch (Sp.pt (.id ℂ)) p i).injective
  simp_rw [pullET_etLift (Y.bc _) f he p i ht h, pullET_etLift (Y.bc _) f he p i ht' h']
  rw [← ((Y.bc _).comp' f _ he).bc_fac]
  simp_rw [etLift_lcomp]
  exact (r.expresses_etAt p σ).map _


lemma Along.expresses_etAt_two {L' : Type} [Field L'] [IsAlgClosed L']
    {t' : L' →+* ℂ} {u' : Sp L' ⟶ Sp K} {Y' : Cell (SchFT L')}
    (f : Y.Along X u) (f' : Y'.Along X u')
    (h : u.pt (Sp.pt t) = Sp.pt s)
    (h' : u'.pt (Sp.pt t') = Sp.pt s)
    {g : L →+* L'} (e : ∀ a, σ.val (t a) = t' (g a))
    (z : Y'.Along Y (Sp.map g)) (sq : Sp.map g ≫ u = u')
    (hz : z.comp' f _ sq = f') :
    Expresses (r.etAt p σ).val
      (fun j => z.pullET p i (f.etLift p i h (r.b j)))
      (fun j => f'.etLift p i h' (r.b j)) := by
  have ht :
      (Sp.map g).pt (Sp.pt (σ.val.symm.toRingHom.comp t')) = Sp.pt t := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    refine congrArg Sp.pt (RingHom.ext fun a => ?_)
    change σ.val.symm (t' (g a)) = t a
    rw [← e, σ.val.symm_apply_apply]
  simp_rw [pullET_etLift z f sq p i ht h, hz]
  exact f'.expresses_etAt r p σ _ _ (fun _ => σ.val.apply_symm_apply _)


omit [DecidableEq n] [Fintype n] in
lemma Along.IsCart.etBasis {f : Y.Along X u} (hf : f.IsCart)
    (h : u.pt (Sp.pt t) = Sp.pt s) :
    FormsBasis ℚ_[p] (fun j => f.etLift p i h (r.b j)) :=
  r.b.formsBasis.map_bc (hf.isBC_etLift ..)


lemma Frames.etAt_eq_etTrans (h : LandsIn s qbar) :
    r.etAt p σ = X.etTrans p (galCRes σ.val) r.b r.b := by
  let τ := galCRes σ.val
  have hτ (a : K) : τ (h.lift a) = h.lift a :=
    Subtype.ext ((galCRes_coe σ.val _).trans (σ.property a))
  have k := qbarPtAt_lift h h hτ
  have e (x : qbar) :
      σ.val (((τ⁻¹).toRingHom x : qbar) : ℂ) = x :=
    (galCRes_coe σ.val _).symm.trans (congrArg qbar.val (τ.apply_symm_apply x))
  exact Units.ext <| ((X.bc _).expresses_etAt r p σ (t :=
      (algebraMap qbar ℂ).comp (τ⁻¹).toRingHom) k h.pt_lift e).unique
    ((X.bc _).expresses_etTrans p k h.pt_lift _ _)
    ((X.isCart_bc _).etBasis r p h.pt_lift).linearIndependent

end OAI.NumberTheory.Transcendence.Cell
