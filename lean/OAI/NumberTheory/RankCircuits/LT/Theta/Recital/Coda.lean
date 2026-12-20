module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Balance
public import OAI.NumberTheory.RankCircuits.LT.Arch.Hall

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


private lemma dampen
    {X : Type} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    (δ : (Ade K)ˣ) {g : X → GL2 (Ade K)} {s : X → (Ade L)ˣ} {w : X → ℂ}
    (cg : Continuous g) (cs : Continuous s) (cw : Continuous w)
    (d : ∀ x, det (g x) = δ * t.NAU (s x))
    (D : Amp X)
    (sound : ∀ h y, D (fun x => w x * b.string (g x) (s x * h) y) = 0) :
    D (fun x => w x * b.theta (g x)) = 0 := by
  by_cases e : ∃ h, t.Hit δ h
  swap
  · have z x : b.theta (g x) = 0 :=
      b.miss (by rwa [d,(t.hit_norm _).exists_mul_iff])
    simp [z]
  have zero h : D (fun x => w x * b.harp (g x) (s x * h)) = 0 := by
    simp_rw [harp_def, ← tsum_mul_left]
    rw [((b.score (h:=fun x => s x * h) cg (by fun_prop)).mul cw).eval]
    simp [sound]
  obtain ⟨h,n⟩ := e
  have form x :
      w x * b.theta (g x) =
      t.beat (fun u => w x * b.harp (g x) (s x * (h * u.val))) := by
    rw [b.hit (show t.Hit (det (g x)) (h * s x) from
        (d x).symm ▸ n.mul (t.hit_norm _)),mul_comm h, t.beat.eval_left]
    · simp only [mul_assoc]
    · fun_prop
  simp_rw [form]
  rw [D.swap t.beat (F:=fun x u => w x * b.harp (g x) (s x * (h * u.val)))]
  · simp [zero]
  · fun_prop

open Clarina

variable (v : Spot K none)

private lemma quiet (g : GL2 (Ade K)) (D : Amp (GL2 ℂ)) (hd : Quiet D) :
    D (fun k => b.theta (g * v.place.postG (pull v (b.tc v) k)) / weight k) = 0 := by
  let j := pull v (b.tc v)
  have cj : Continuous j := continuous_pull ..
  obtain ⟨U,c,q,z⟩ := t.clarina_shift v (b.tc v)
  simp_rw [div_eq_inv_mul]
  refine b.dampen (det g)
    (w:=fun k => (weight k)⁻¹) (g:=fun k => g * v.place.postG (j k)) (s:=fun k => t.postU v (U k))
    (continuous_const.mul (v.place.continuous_postG.comp cj))
    ((t.continuous_postU v).comp c) (continuous_weight.inv₀ weight_ne) ?_ D ?_
  · intro k
    rw [map_mul,Place.det_postG,NAU_postU,q]
  have gainU k : b.gain (t.postU v (U k)) = weight k := by
    rw [gain_post,q,Spot.mass,b.tc,b.arch,mul_one,Real.sqrt_sq (norm_nonneg _),
      ← v.norm_cplx (b.tc v),project_det,project_pull]
    rfl
  intro h y
  let x := h.val * Ade.diag y
  let f k := (b.note v).play (v.place.readG g * j k) ((U k).val * t.ear v x)
  have cf : Continuous f := (b.note v).continuous_play
    (continuous_const.mul cj) ((Units.continuous_val.comp c).mul continuous_const)
  have tok k : (weight k)⁻¹ * b.string (g * v.place.postG (j k))
      (t.postU v (U k) * h) y = b.gain h * b.rest v g x * f k := by
    rw [string_def,map_mul,gainU,mul_assoc (weight k),
      inv_mul_cancel_left₀ (weight_ne k),Units.val_mul,mul_assoc _ _ (Ade.diag y)]
    change b.gain h * b.packet _ (t.post v _ * x) = _
    rw [b.packet_right, mul_assoc]
  have eq : D f = 0 := z D hd _ _
  simp_rw [tok]
  rw [D.eval_left _ cf, eq, mul_zero]

lemma knob [CFT.Global] (A : Knob) : (A.ade v).act b.theta = b.theta := by
  funext g
  let ins k := v.place.postG (pull v (b.tc v) k)
  have ci : Continuous ins := v.place.continuous_postG.comp (continuous_pull ..)
  have c : Continuous (fun x => b.theta (g * x)) := by fun_prop
  rw [Amp.act_eq,A.ade_complex v (b.tc v)]
  change (A.complex.push ins) _ = _
  rw [Amp.push_apply _ ci c]
  have m : A.complex (fun k => weight k / R k) = 1 := by
    simpa [Amp.act_eq,Arch.globe,Arch.rowSize,weight,R] using congrFun A.globe_fixed 1
  have e : A.complex (fun k => b.theta (g * ins k)) = b.theta (g * ins 1) := by
    refine calm A.complex (fun _ => A.point_complex) m (F:=fun k => b.theta (g * ins k))
      (c.comp ci) (fun z => ?_) (b.quiet v g)
    unfold ins
    rw [map_one,map_one,mul_one,map_scalar,Place.postG_scalar,b.center]
  exact e.trans (by simp [ins])

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
