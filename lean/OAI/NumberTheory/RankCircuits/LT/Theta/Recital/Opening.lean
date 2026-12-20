module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Resolve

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
private lemma orth (a : K) :
    holoMean K (fun x => Ade.ψ (x * Ade.diag a)) = if Ade.diag a = 0 then 1 else 0 := by
  split
  next e => simp [e,holoMean_const]
  next ne =>
    let f x := Ade.ψ (x * Ade.diag a)
    have c : Continuous f :=
      Ade.continuous_ψ.comp (continuous_id'.mul continuous_const)
    have p : HoloPeriodic f := fun b x => by
      unfold f
      rw [add_mul,AddChar.map_add_eq_mul,← map_mul Ade.diag,Ade.ψ_diag,one_mul]
    by_contra h
    refine ne (Ade.zero_of_ψ _ (fun y => ?_))
    apply mul_right_cancel₀ (show holoMean K f ≠ 0 from h)
    rw [one_mul,mul_comm (Ade.diag a),← (holoMean K).eval_left _ c,
        ← holoMean_shift c p y]
    congr 1; funext x
    unfold f
    rw [add_mul,AddChar.map_add_eq_mul]

private def curl (a : K) (g : GL2 (Ade K)) (h : (Ade L)ˣ) :=
  holoMean K (fun x => Ade.ψ (x * - Ade.diag a) * b.harp (upper x * g) h)

private lemma cont_curl (a : K) (g : GL2 (Ade K)) :
    Continuous (b.curl a g) :=
  (holoMean K).continuous (F:=fun h x => Ade.ψ (x * - Ade.diag a) * b.harp (upper x * g) h)
    (by change Continuous (fun p : _ × _ => _); fun_prop)

variable {g : GL2 (Ade K)} {h : (Ade L)ˣ}

private lemma turn (a : K) (m : t.Hit (det g) h) :
    holoMean K (fun x => Ade.ψ (x * - Ade.diag a) * b.theta (upper x * g)) =
      t.beat (fun u => b.curl a g (h*u.val)) := by
  unfold curl
  rw [← (holoMean K).swap t.beat (F:=fun x u =>
    Ade.ψ (x * - Ade.diag a) * b.harp (upper x * g) (h*u.val))]
  · congr 1; funext x
    have e : t.Hit (det (upper x * g)) h := by simpa
    rw [b.hit e,t.beat.eval_left]
    fun_prop
  · fun_prop

private lemma curl_sum (a : K) (m : t.Hit (det g) h) :
    b.curl a g h = ∑' y,
      if t.frequency (det g) h y = Ade.diag a then b.string g h y else 0 := by
  unfold curl
  simp_rw [harp_def,← tsum_mul_left]
  have c : Continuous (fun x => Ade.ψ (x * - Ade.diag a)) := by fun_prop
  rw [((b.score (g:=fun x => upper x * g) (by fun_prop)
    (continuous_const (y:=h))).mul c).eval]
  refine tsum_congr fun y => ?_
  obtain ⟨z,e⟩ := m.frequency y
  simp_rw [string_up,e,← mul_assoc,← AddChar.map_add_eq_mul,
    ← mul_add,← map_neg,← map_add]
  rw [Amp.eval_right,orth]
  · rw [map_add,map_neg,neg_add_eq_zero]
    split
    next eq => rw [ite_eq_left eq.symm,one_mul]
    next ne => rw [ite_eq_right (Ne.symm ne),zero_mul]
  · fun_prop

omit [CFT.Post] in
private lemma beat_gain :
    t.beat (fun u => b.gain u.val) = 0 := by
  let f (u : t.circle) := b.gain u.val
  have c : Continuous f := by fun_prop
  have d : t.Round f := fun u a => by
    change b.gain (u.val * Ade.diagU a) = _
    rw [map_mul,gain_prin,mul_one]
  obtain ⟨x,hx,ne⟩ := b.nt
  have m : x ∈ t.circle := by
    change t.NAU x ∈ Ade.diagU.range
    rw [hx]
    exact one_mem _
  let u : t.circle := ⟨x,m⟩
  have e : b.gain u.val = b.χ x := by simp [gain_def,(t.hit_circle u).mass,u]
  change t.beat f = 0
  by_contra z
  apply ne
  apply mul_right_cancel₀ z
  rw [← e, ← t.beat.eval_left _ c, one_mul,← t.halo.shift c d u]
  congr 1; funext v
  exact (map_mul b.gain u.val v.val).symm

lemma beat_string_zero (g : GL2 (Ade K)) (h : (Ade L)ˣ) :
    t.beat (fun u => b.string g (h*u.val) 0) = 0 := by
  simp only [string_def,map_mul,map_zero,mul_zero]
  rw [t.beat.eval_right,t.beat.eval_left,b.beat_gain,mul_zero,zero_mul]
  all_goals fun_prop


lemma cusp : Cuspidal b.theta := by
  intro g
  by_cases e : ∃ h, t.Hit (det g) h
  · obtain ⟨h,m⟩ := e
    have c (u : t.circle) : b.curl 0 g (h*u.val) = b.string g (h*u.val) 0 := by
      rw [b.curl_sum 0 (m.right u)]
      simp [frequency_zero]
    simpa [c,b.beat_string_zero] using b.turn 0 m
  · have z x : b.theta (upper x * g) = 0 := b.miss (by simpa using e)
    simp [z]

private lemma curl_one (u : t.circle) :
    b.curl 1 1 u.val = ∑' y : L,
      if t.NA (u.val.val * Ade.diag y) = 1 then b.string 1 u.val y else 0 := by
  simpa [frequency] using b.curl_sum 1 (g:=1) (by simpa using t.hit_circle u)

private lemma string_nonneg (u : t.circle) (y : L)
    (e : t.NA (u.val.val * Ade.diag y) = 1) : 0 ≤ b.string 1 u.val y := by
  have ne : y ≠ 0 := by
    intro z
    have h := (frequency_zero (t:=t) (h:=u.val) (δ:=1) y).mpr z
    simp [frequency,e] at h
  let a := Units.mk0 y ne
  let v := u.val * Ade.diagU a
  have n : t.NAU v = 1 := Units.ext e
  rw [string_def,gain_def,(t.hit_circle u).mass]
  by_cases h : b.packet 1 v.val = 0
  · change 0 ≤ _ * b.packet 1 v.val
    rw [h,mul_zero]

  have z : b.χ u.val = 1 := by
    simpa [v,b.prin] using b.χ_packet v n h
  simpa [z] using b.packet_nonneg (u.val.val * Ade.diag y)

private lemma curl_nonneg (u : t.circle) : 0 ≤ b.curl 1 1 u.val := by
  rw [b.curl_one u]
  refine tsum_nonneg fun y => ?_
  split
  next e => exact b.string_nonneg u y e
  exact le_rfl

private lemma curl_pos : 0 < b.curl 1 1 1 := by
  rw [show 1 = (1 : t.circle).val by rfl,b.curl_one]
  let S := {y : L | t.NA ((1 : t.circle).val.val * Ade.diag y) = 1}
  have s := (b.summable_string 1 (1 : t.circle).val).indicator S
  apply s.tsum_pos
  · intro y
    rw [Set.indicator_apply]
    split
    next e => exact b.string_nonneg 1 y e
    exact le_rfl
  · rw [Set.indicator_of_mem (a:=1) (show 1 ∈ S from by simp [S])]
    simpa [string_def] using b.packet_pos

lemma nonzero : b.theta ≠ 0 := by
  have r : t.Round (fun u => b.curl 1 1 u.val) := by
    intro u a
    change b.curl _ _ _ = b.curl _ _ _
    unfold curl
    congr 1; funext x
    congr 1
    exact b.harp_prin _ u.val a
  have p := t.halo.pos ((b.cont_curl 1 1).comp continuous_subtype_val)
    r (fun u => (b.curl_nonneg u).1) ⟨1,b.curl_pos.1⟩
  intro h
  have m : t.Hit (det 1) 1 := by simpa using t.hit_norm 1
  have e : t.beat (fun u => b.curl 1 1 u.val) = 0 := by
    simpa [h] using (b.turn 1 m).symm
  simp [Function.comp_def,e] at p

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
