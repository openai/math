/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Ride

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA

open Growth HX Classical
set_option synthInstance.maxSize 4096

namespace Cab
variable {k : NF} {I : NSA.Obj.{0}} {p : HPrime} {e : ℕˢ} {w w' : Cab k I}

@[internal] def Close (p : HPrime) (e : ℕˢ) (w w' : Cab k I) :=
  ∀ i : k.Iris, i.p = p → ∀ σ, i.Capped (p.num⁻¹ ^ e) (w i σ - w' i σ)

lemma Close.loToHi (h : Close p e w w') : Close p e w.loToHi w'.loToHi :=
  fun _ g _ => by rw [loToHi_apply,loToHi_apply]; exact h _ g _

end Cab

namespace Station
open Params Chassis Sheets Plates Trial Factory
private lemma pad_std {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (p : Nat.Primes) (e : ℕ) (w w' : Focus K → Gal(K/ℚ) → Matrix I I K)
    (h : ∀ i : Focus K, i.p = p → ∀ σ x y,
      ‖i.emb ((w i σ - w' i σ) x y)‖ ≤ (p.val:ℝ)⁻¹ ^ e) :
    ∃ D : FinEmb K p → Gal(K/ℚ) → Matrix I I K,
      (∀ (v : FinEmb K p) (σ : Gal(K/ℚ)) i j, ‖v (σ (D v σ i j))‖ ≤ 1) ∧
      (fun v σ => w (Focus.see v σ) σ) =
        (fun v σ => w' (Focus.see v σ) σ) +
        (fun _ _ => (p.val:K) ^ (e:ℤ) • (1:Matrix I I K)) * D := by
  have pp := p.prop.pos
  refine ⟨fun v σ => .of fun i j =>
    ((p.val:K)^e)⁻¹ * (w (Focus.see v σ) σ - w' (Focus.see v σ) σ) i j, ?_, ?_⟩
  · intro v σ i j
    let x := (w (Focus.see v σ) σ - w' (Focus.see v σ) σ) i j
    have hx : ‖v (σ x)‖ ≤ (p.val:ℝ)⁻¹ ^ e :=
      (focusEmb_norm (RingHom.comp v σ.toRingEquiv.toRingHom) _).symm.trans_le
        (h (Focus.see v σ) rfl σ i j)
    change ‖v (σ (_ * x))‖ ≤ 1
    simpa only [map_mul, map_inv₀, map_pow, map_natCast, norm_mul, norm_inv, norm_pow,
      cp_norm_p] using
      (inv_mul_le_iff₀ (by positivity)).mpr (hx.trans_eq (mul_one _).symm)
  · funext v σ
    simp only [Pi.add_apply, Pi.mul_apply,zpow_natCast, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_inv_cancel_left₀,
      Matrix.sub_apply, add_sub_cancel]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)

variable (z : Station) {p : HPrime} {e : ℕˢ} {w w' : z.Cabs}

lemma gap_of_close (h : Cab.Close p e w w') :
    ∃ D : z.localMat p, z.OkLocal D ∧
      w.lamp p = w'.lamp p + z.vertical p (z.powMat p e) * D := by
  have f := z.finite
  standardize with h f
  let := @Fintype.ofFinite _ f
  exact pad_std p e w w' h

variable [PlaceAPI]

lemma lensDrive_close {s t} (r : z.Road s t p) (hw : w.Ignites p) (hw' : w'.Ignites p)
    (he : (s.t + t.t / p.num) * p.log ≤ₐ[z.sharp.v] z.fare p e)
    (h : Cab.Close p e w w') :
    z.lensDrive s t p w = z.lensDrive s t p w' := by
  obtain ⟨D, ok, eD⟩ := z.gap_of_close h.loToHi
  have c := z.valid_canon
  have d := z.flies_coherent ok (z.coherent_unram r.2 _)
    (le_refl (Mode.shape Mode.canon)) le_rfl t
  have q := z.flies_pow t p .canon e
  have ker := z.le_hi_ker r.1 (e := e) (by rwa [show p.num ^ (1:ℕˢ) = p.num by standardize; simp])
  ext x
  obtain ⟨y,rfl⟩ := z.hi_surj r.1 x
  rw [←Hom.comp_apply, ←Hom.comp_apply, z.lensDrive_hi r hw, z.lensDrive_hi r hw', eD,
    z.fly_add r.1.high r.1.has c c (z.flies_lamp r.2 hw'.loToHi ..) (z.flies_mul q d),
    z.fly_mul r.1.high r.1.has c c c q d,
    Hom.comp_apply, Hom.comp_apply, Hom.add_apply, Hom.apply_add, Hom.comp_apply]
  exact add_eq_left.mpr (Hom.mem_ker.mp <| ker (Hom.mem_range.mpr ⟨_,rfl⟩))

end Station
end OAI.NumberTheory.RankCircuits.Square
