module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurGal
public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurComplex
public import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightInterpolate

/-!
# Reduction of complex symbol families

After normalization at the scalar symbols, all transformation
laws reduce directly. For the Galois law pass via the integral
action on parabolic classes.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat.MZ

open Nat (Primes)
open Arith Arith.Local Filter LLC

variable {p q : Primes} {ρ : Res p}

section

variable {L V W : Type}
  [AddCommGroup L] [AddCommGroup V] [AddCommGroup W]
  [Module (OBar p) L] [Module ℂ V] [Module (kBar p) W]
open IsLocalRing

variable (j : L →ₛₗ[oToC p] V) (k : L →ₛₗ[residue (OBar p)] W)
variable (hj : Function.Injective j)
include hj

lemma carries_smul (x y : L) (c)
    (h : j x = oToC p c • j y) :
    k x = residue _ c • k y := by
  rw [← k.map_smulₛₗ, hj (h.trans (j.map_smulₛₗ ..).symm)]

lemma carries {I : Type*} [Fintype I] (x : L) (y : I → L) (c : I → OBar p)
    (h : j x = ∑ i, oToC p (c i) • j (y i)) :
    k x = ∑ i, residue _ (c i) • k (y i) := by
  simp only [← j.map_smulₛₗ, ← map_sum] at h
  simp only [hj h, map_sum, k.map_smulₛₗ]

end

open IsLocalRing

variable {m : Lvl} {t : Test (OBar p) GLAd}
variable {P : GalPat p}
variable {x : Fin 2 × t.IX → Scalar (K m) (OBar p)}
variable {f : NF 0} {r : GR GQ (OBar p)}

variable (hx : Valid P f (r.map (oToC p)) (t := t.map (oToC p))
  (fun ij => Scalar.map (oToC p) (x ij)))
include hx

lemma columns_reduction (i) :
    (t.map (residue _)).AreColumns (rep p) (fun j => (Scalar.map (residue _) (x (i, j))).val) := by
  intro g j
  funext n
  have h := congrFun (hx.columns i g j) n
  simp only [Finset.sum_apply, Pi.smul_apply] at h ⊢
  exact carries (oToC p).toSemilinearMap (residue _).toSemilinearMap (oToC_injective p)
    (shift g (x (i, j)).val n) (fun b => (x (i, b)).val n) (fun b => t.ρ g b j) h

lemma galois_reduction (hr : r.reduceBar = ρ.toBar) (j) :
    Galois ρ P.residueActions m (fun i => (Scalar.map (residue _) (x (i, j))).val) := by
  refine ⟨fun i => (Scalar.map _ (x (i, j))).prop, ?_⟩
  change Columns ρ _ (fun i => Scalar.restrict (Scalar.map _ (x (i, j))))
  intro g i
  have h := hx.gal i j g
  simp only [Scalar.restrict_map, P.to_complex] at h
  simp only [Scalar.restrict_map, P.to_residue, ← hr]
  exact carries (Par.map (oToC p)) (Par.map (residue _)) (Par.map_injective _ (oToC_injective p))
    _ (fun a => Scalar.restrict (x (a, j))) (fun a => (r g).val a i) h

open Weight

omit hx in
lemma red_eq {z a} (h : Red p z a) (x y : Ind → OBar p)
    (he : oToC p ∘ x = z • (oToC p ∘ y)) :
    residue _ ∘ x = algebraMap (ZMod p) (kBar p) a • (residue _ ∘ y) := by
  obtain ⟨v, rfl, hv⟩ := h
  rw [← hv]
  exact funext fun i => carries_smul (oToC p).toSemilinearMap
    (residue _).toSemilinearMap (oToC_injective p) (x i) (y i) v (congrFun he i)

lemma eigen_reduction (hf : (two f).Residual ρ) (ij) :
    Eigen ρ (Scalar.map (residue _) (x ij)).val := by
  let y := (x ij).val
  filter_upwards [hx.eigen ij, hf] with v hv hg
  constructor
  · rw [Res.toBar, GR.tr_map]
    refine (comp_opT (OBar p) (kBar p) (residue _) v y).symm.trans (red_eq hg.1 _ y ?_)
    rw [two_T, comp_opT _ ℂ]
    exact hv.1
  · have hs := red_eq hg.2 (GLAd.opS (raw (OBar p) (OBar p)) v y) y (by
        rw [two_S, comp_opS _ ℂ]; exact hv.2)
    rw [map_one, one_smul, comp_opS _ (kBar p)] at hs
    exact hs


end Pat.MZ
end OAI.NumberTheory.Transcendence.Modularity
