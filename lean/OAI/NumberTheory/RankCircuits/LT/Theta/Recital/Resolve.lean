module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Stile
public import OAI.NumberTheory.RankCircuits.LT.Amp.AddBank
public import OAI.NumberTheory.RankCircuits.LT.Amp.Pivot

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


lemma continuous_pitch (h : (Ade L)ˣ) (a : L) :
    Continuous fun g => pitch (b.lull g h) a := by
  simp_rw [pitch_def]
  refine (holoMean L).continuous (F:=fun g x =>
    Ade.ψ (Ade.diag a * x) * leaf (b.lull g h) x) ?_
  refine (Ade.continuous_ψ.comp (continuous_const.mul continuous_snd)).mul ?_
  exact (((b.feather.scale (continuous_const (y:=h))).comp
    continuous_fst).slide continuous_snd).score.continuous

omit [CFT.Post] in
private lemma spot_mul (v : Place K) (x : v.F) (y : Ade K) :
    v.send x * y = v.send (x * v.read y) := by
  refine Ade.ext_place fun w => ?_
  rw [map_mul]
  by_cases h : w = v
  · subst w
    rw [Place.read_send,Place.read_send]
  rw [Place.read_send_of_ne h,Place.read_send_of_ne h,zero_mul]

open Multiplicative in
lemma pitch_lower (h : (Ade L)ˣ) (a : L) (s : Ade K) (g : GL2 (Ade K)) :
    pitch (b.lull (lower s * g) h) a =
      Ade.ψ (s * (-(det g).val * t.NA (Ade.diag a * h⁻¹.val))) *
        pitch (b.lull g h) a := by
  let c (g : GL2 (Ade K)) := -(det g).val * t.NA (Ade.diag a * h⁻¹.val)
  let F g := pitch (b.lull g h) a
  refine (Ade.placeA K).induct
    (P:=fun x => ∀ j, F (lower x.toAdd * j) = Ade.ψ (x.toAdd * c j) * F j)
    ?_ ?_ ?_ ?_ (ofAdd s) g
  · simp
  · intro v x j
    change _ = Ade.ψ (v.send x.toAdd * _) * _
    rw [spot_mul,Place.ψ_send]
    exact b.pitch_slot j h a v.spot x.toAdd
  · intro x y hx hy j
    have cc : c (lower y.toAdd * j) = c j := by simp [c]
    rw [toAdd_mul,lower_add,mul_assoc,hx,hy,cc,add_mul,AddChar.map_add_eq_mul,mul_assoc]
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun j => ?_
    have v : Continuous (fun x : Multiplicative (Ade K) => x.toAdd) := continuous_id'
    exact isClosed_eq
      ((b.continuous_pitch h a).comp ((continuous_lower.comp v).mul continuous_const))
      ((Ade.continuous_ψ.comp (v.mul continuous_const)).mul continuous_const)

end Theta.Duet.Baton

namespace Theta.Duet

variable {t : Duet K L}

/-- Relative norm as frequency. -/
def frequency (t : Duet K L) (δ : (Ade K)ˣ) (h : (Ade L)ˣ) (x : L) :=
  t.NA (h.val * Ade.diag x) * δ⁻¹.val

variable {δ : (Ade K)ˣ} {h : (Ade L)ˣ}

lemma Hit.frequency (m : t.Hit δ h) (x : L) :
    ∃ c, t.frequency δ h x = Ade.diag c := by
  obtain ⟨a,e⟩ := m
  refine ⟨normMap t.i x * a.val, ?_⟩
  rw [Duet.frequency,map_mul,mul_comm (t.NA _),mul_assoc,map_mul Ade.diag,
    ← Ade.normMap_diag]
  change _ = _ * (Ade.diagU a).val
  rw [e,div_eq_mul_inv]
  rfl

lemma frequency_zero (x : L) : t.frequency δ h x = 0 ↔ x = 0 := by
  constructor
  · intro e
    by_contra n
    let u := h * Ade.diagU (Units.mk0 x n)
    exact (t.NAU u * δ⁻¹).ne_zero e
  · rintro rfl
    rw [frequency,map_zero,mul_zero]
    suffices t.NA 0 = 0 by rw [this,zero_mul]
    apply Ade.ext_place
    intro w
    rw [map_zero w.read,show w = w.spot.place by rfl, ← q_ear, map_zero,q_zero]


namespace Baton

variable (b : t.Baton)
variable [CFT.Post]

lemma string_up (g : GL2 (Ade K)) (h : (Ade L)ˣ) (x : L) (s : Ade K) :
    b.string (upper s * g) h x = Ade.ψ (s * t.frequency (det g) h x) * b.string g h x := by
  rw [frequency,string_def,string_def,b.packet_upper,mul_left_comm]

variable (g : GL2 (Ade K))

lemma up (s : K) : b.theta (upper (Ade.diag s) * g) = b.theta g := by
  refine b.together_det (by simp) fun h m => ?_
  rw [harp_def,harp_def]
  refine tsum_congr fun x => ?_
  obtain ⟨c,e⟩ := m.frequency x
  rw [string_up,e,← map_mul,Ade.ψ_diag,one_mul]

lemma down (s : K) : b.theta (lower (Ade.diag s) * g) = b.theta g := by
  refine b.together_det (by simp) fun h m => ?_
  rw [harp_leaf,harp_leaf]
  rw [(b.print _ h).leaf_eq (b.print g h)]
  intro a
  obtain ⟨c,e⟩ := m.inv.frequency a
  rw [frequency, inv_inv,mul_comm _ (Ade.diag a),mul_comm _ (det g).val] at e
  rw [pitch_lower,neg_mul,e,← map_neg,← map_mul,Ade.ψ_diag,one_mul]

lemma diag (a : Kˣ) : b.theta (diagA (Ade.diagU a) * g) = b.theta g := by
  refine b.together (by simp [mul_comm]) (t.hit_prin a) fun h _ => ?_
  rw [one_mul,harp_def,harp_def]
  exact tsum_congr fun _ => by rw [string_def,string_def,packet_diagA]

lemma rational (x : GL2 K) (g : GL2 (Ade K)) :
    b.theta (map Ade.diag x * g) = b.theta g := by
  refine GL.induct (P:=fun x => ∀ g, b.theta (map Ade.diag x * g) = b.theta g)
    ?_ ?_ ?_ ?_ x g
  · intro z j
    rw [map_diagA]
    exact b.diag j z
  · intro s j
    rw [map_upper,b.up]
  · intro j
    rw [GL.turn_factor,map_mul,map_mul,map_upper,map_lower,
      mul_assoc,mul_assoc,b.up,b.down,b.up]
  · intro a c ha hc j
    rw [map_mul,mul_assoc,ha,hc]

end Baton
end Theta.Duet
end OAI.NumberTheory.RankCircuits.LT
