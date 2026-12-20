module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Opening
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Balance
public import OAI.NumberTheory.RankCircuits.LT.Kernel.GroundFloor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


omit [CFT.Post] in
private lemma dial_norm (t : Duet K L) (r : ℝ) :
    t.NAU (Ade.dial L r) = Ade.dial K (r+r) := by
  have i : (Ade.dial L r).val = Ade.map t.i (Ade.dial K r).val := by
    change Ade.post none (algebraMap ℝ (B L none) _) =
      Ade.map t.i (Ade.post none (algebraMap ℝ (B K none) _))
    refine Ade.ext ?_
    rintro (_|p)
    · rw [Ade.map_apply,Ade.post_apply,Ade.post_apply]
      ext; simp
    · rw [Ade.map_apply,Ade.post_apply_of_ne (by simp),
          Ade.post_apply_of_ne (by simp),map_one]
  refine Units.ext ?_
  change t.NA _ = _
  rw [i, Flight.NA_i,t.two,sq,Ade.dial_add,Units.val_mul]

omit [CFT.Post] in
private lemma dial_gain (r : ℝ) :
    ‖b.gain (Ade.dial L r)‖ = Real.exp r ^ Module.finrank ℚ K := by
  have e : b.χ (Ade.dial L r) = 1 := by
    simpa using (b.lc.comp_continuous (Ade.continuous_dial L)).apply_eq_of_preconnectedSpace r 0
  rw [gain_def,e,mul_one,(t.hit_norm _).mass,dial_norm,Ade.mass_dial,Real.exp_add,
      mul_pow,← sq, Real.sqrt_sq (by positivity),Complex.norm_real,Real.norm_of_nonneg (by positivity)]

private lemma bound_high {G : Set (GL2 (Ade K))} {H : Set (Ade L)ˣ}
    (kg : IsCompact G) (kh : IsCompact H) :
    ∃ C, ∀ g ∈ G, ∀ h ∈ H, ∀ r : ℝ, 0 ≤ r →
      let j := diagA (Ade.dial K (r+r)) * g
      let v := Ade.dial L r * h
      ‖b.harp j v - b.string j v 0‖ ≤ C := by
  obtain ⟨D,d⟩ := kh.exists_bound_of_continuousOn b.continuous_gain.continuousOn
  obtain ⟨C,c⟩ := ((b.feather.comp continuous_fst).scale continuous_snd).scaled_sum
      _ (kg.prod kh) (Module.finrank ℚ K)
  refine ⟨D * C, fun g hg h hh r hr => ?_⟩
  dsimp only
  simp_rw [harp_def,string_def,b.packet_diagA]
  rw [mul_comm _ h,tsum_mul_left,← mul_sub,map_mul,mul_assoc,norm_mul,norm_mul,dial_gain]
  have dd := d h hh
  refine mul_le_mul dd ?_ (by positivity) ((norm_nonneg _).trans dd)
  simpa only [Units.val_mul,mul_assoc,map_zero,mul_zero] using c (g,h) ⟨hg,hh⟩ r hr

open Kernel

lemma bounded [CFT.Global] [GroundFloor] :
    ∃ C, ∀ g, ‖b.theta g‖ ≤ C := by
  have period : Kernel.Periodic 2 b.theta := periodic_of b.rational (fun g => by
    rw [(scalar_commute g _).eq,b.center])
  obtain ⟨G,kg,red⟩ := (floorAt K (s:=2) (by norm_num)).siegel
  obtain ⟨H,kh,lift⟩ := t.lift_hits (kg.image continuous_det)
  obtain ⟨S,ks,bd⟩ := t.halo.bound
  obtain ⟨C,c⟩ := b.bound_high kg ((kh.prod ks).image
    (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
  refine ⟨max C 0, fun x => ?_⟩
  obtain ⟨γ,n,g,hg,rfl⟩ := red x
  have pow (a : ℕ) : Ade.dial K 2 ^ a = Ade.dial K (a+a) := by
    induction a with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,ih,← Ade.dial_add,Nat.cast_succ]
      congr 1; ring
  rw [mul_assoc,period,pow]
  set j := diagA (Ade.dial K (n+n)) * g
  have detj : det j = det g * t.NAU (Ade.dial L n) := by
    simp [j,dial_norm,mul_comm]
  by_cases m : ∃ h, t.Hit (det j) h
  swap
  · rw [b.miss m,norm_zero]
    exact le_max_right ..
  rw [detj,(t.hit_norm _).exists_mul_iff] at m
  obtain ⟨h,hh,e⟩ := lift _ ⟨g,hg,rfl⟩ m

  let v := Ade.dial L n * h
  have mv : t.Hit (det j) v := by
    rw [detj,mul_comm]
    exact (t.hit_norm _).mul e
  rw [b.hit mv, ← sub_zero (t.beat _), ← b.beat_string_zero j v, ← Amp.eval_sub]
  · rw [← one_mul (max C 0)]
    refine bd.le ((b.continuous_harp continuous_const (by fun_prop)).sub
      ((b.score continuous_const (by fun_prop)).cont _))
      (le_max_right ..) fun u hu => ?_
    change ‖b.harp j (v * u.val) - b.string j (v * u.val) 0‖ ≤ _
    unfold v
    rw [mul_assoc]
    exact le_max_of_le_left (c g hg _ ⟨(h,u),⟨hh,hu⟩,rfl⟩ n (by positivity))
  · fun_prop
  · exact (b.score continuous_const (by fun_prop)).cont _

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
