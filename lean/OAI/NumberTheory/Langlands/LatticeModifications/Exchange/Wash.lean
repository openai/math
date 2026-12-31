module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Twirl
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Whisper

/-!
# Finite-level paint compatibility

Compare full paint divided determinants across arbitrary finite-level
coherent actor data. In particular if the level exceeds n then we can
specialize the resulting relation to p = t = 0.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)
open AG JetRing
open _root_.WittVector (constantCoeff teichmuller)

variable {p n : ℕ} {E R : Type} [CommRing R] {x y : Step n E}

lemma dye_dvd {t u v : R} (h : t = u*v) (e : E) (hi : Bool) :
    dye x y t u v e hi ∣ t ^ n := by
  have hu : u ∣ t := ⟨v,h⟩
  have hv : v ∣ t := ⟨u,h.trans (mul_comm ..)⟩
  have ht : t ∣ t^n := dvd_pow_self _ (x.rank_pos.trans_le x.rank_le).ne'
  let r := Fintype.card (x.BlockIdx e true)
  have hr : r ≤ n := (Fintype.card_subtype_le (x.blockPred e true)).trans (Fintype.card_fin n).le
  have d : t^r ∣ t^n := pow_dvd_pow _ hr
  have last (w : R) (hw : w ∣ t) (pos : r ≠ 0) : t^(r-1)*w ∣ t^n := by
    refine dvd_trans (mul_dvd_mul_left _ hw) ?_
    rwa [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero pos)]
  unfold dye
  dsimp only
  split_ifs
  · exact hv.trans ht
  · exact hu.trans ht
  · exact one_dvd _
  · exact last u hu ‹_›
  · exact last v hv ‹_›
  · exact one_dvd _
  · exact d

variable [Fact p.Prime] [ZeroCast R p] [PerfectRing R p]
  {T : Tile p R} (good : T.Good)
  {l m : ℕ∞}
local notation "W" => WittVector p R
local notation "τ" => teichmuller p

include good in
lemma cancel_t (h : l+1 ≤ m) {s : JetRing p m R} (hs : of T.α ∣ of (τ T.t) * s) :
    of T.α ∣ lower (le_self_add.trans h) s := by
  have hs' : of T.α ∣ of T.γ * s := by
    have e : T.γ = T.α + (T.ea - T.eg) * τ T.t := by
      rw [mul_comm,mul_sub,Tile.α,sub_add_sub_cancel]
      rfl
    rw [e,map_add,map_mul,add_mul,mul_assoc]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right hs _)
  obtain ⟨b,hb⟩ := hs'
  obtain ⟨c,hc,-⟩ := good.stutter_lower h (hb.trans (mul_comm ..))
  rw [hc,lower_of]
  exact dvd_mul_left ..

include good in
lemma cancel_pow_t {k : ℕ} (h : l+k ≤ m) {s : JetRing p m R}
    (hs : of T.α ∣ of (τ T.t) ^ k * s) :
    of T.α ∣ lower (le_self_add.trans h) s := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero,one_mul] at hs
    simpa using map_dvd (lower (le_self_add.trans h)) hs
  | succ k ih =>
    have h' : l+k+1 ≤ m := by simpa [add_assoc] using h
    rw [pow_succ',mul_assoc] at hs
    have d := cancel_t good h' hs
    rw [map_mul,map_pow,lower_of] at d
    simpa only [lower_lower] using ih le_rfl d

variable {u v u' v' r : R} {e : E} {hi : Bool}

include good in
lemma cancel_dye (h : l+n ≤ m) (ht : T.t = u*v) {s : JetRing p m R}
    (hs : of T.α ∣ of (τ (dye x y T.t u v e hi)) * s) :
    of T.α ∣ lower (le_self_add.trans h) s := by
  apply cancel_pow_t good h
  refine dvd_trans hs (mul_dvd_mul_right ?_ _)
  rw [← map_pow,← map_pow]
  exact map_dvd of (map_dvd (τ) (dye_dvd ht e hi))

variable {d d' : Square n E (WittVector p R)} {z z' : WittVector p R}

omit [ZeroCast R p] [PerfectRing R p] in
private lemma paint_spec {S : Type} [CommRing S] (f : JetRing p m R →+* S)
    (hf : f (of T.α) = 0) (hp : Paint x y T d u v e hi z) :
    f (y.block e hi (MatFamily.map of (d.K x T.γ))).det =
      f (of (τ (dye x y T.t u v e hi))) * f (of z) := by
  have h := map_dvd f (map_dvd of hp.factor)
  rw [hf,zero_dvd_iff,map_sub,map_sub,sub_eq_zero,map_mul,map_mul] at h
  rwa [Step.block_map, ← RingHom.map_det]

variable {γ α : JetRing p m R}
  (hg : of T.γ = γ) (ha : of T.α = α)
  {P : x.Edge γ} {Q U : y.Edge α} {V : x.Edge γ}
  (hd : d.Valid x y T.γ T.α) (hd' : d'.Valid x y T.γ T.α)
  (co : (d.map of).Coheres (d'.map of) P Q U V)
  (ht : T.t = u'*v') (hp : Paint x y T d u v e hi z) (hp' : Paint x y T d' u' v' e hi z')
  (hr : dye x y T.t u v e hi = r * dye x y T.t u' v' e hi)
include good hg ha hd hd' co ht hp hp' hr

lemma wash_lower (h : l+n ≤ m) :
    of T.α ∣ lower (le_self_add.trans h)
      ((y.block e hi (matrix U.src)).det * (of (τ r) * of z) -
        of z' * (y.block e hi (matrix Q.src)).det) := by
  subst γ α
  apply cancel_dye (x := x) (y := y) (e := e) (hi := hi) good h ht
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    map_mul,map_sub,mul_sub,sub_eq_zero,map_mul,map_mul,map_mul]
  let f := Ideal.Quotient.mk (Ideal.span {of (l := m) T.α})
  have hf : f (of T.α) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hK := co.K
  rw [d.K_map,d'.K_map] at hK
  have det := congrArg (fun A => f (y.block e hi A).det) hK
  rw [U.across.map_det_block_mul ((hd.across good.reg_α).map of) hf,
    ((hd'.across good.reg_α).map of).map_det_block_mul Q.across hf,
    paint_spec f hf hp,paint_spec f hf hp',hr,map_mul,map_mul,map_mul] at det
  rw [mul_left_comm, ← mul_assoc _ (f (of (τ r))), mul_comm _ (f (of (τ r))), det,
    mul_assoc]

lemma wash_residue (h : 1 + (n:ℕ∞) ≤ m) {S : Type} [CommRing S] (f : R →+* S)
    (hf : f T.t = 0) :
    f (residue (zero_lt_one.trans_le (le_self_add.trans h)) (y.block e hi (matrix U.src)).det)
      * (f r * f (constantCoeff z)) =
    f (constantCoeff z') *
      f (residue (zero_lt_one.trans_le (le_self_add.trans h)) (y.block e hi (matrix Q.src)).det) := by
  let φ := residue (p := p) (R := R) (show (0:ℕ∞) < 1 from zero_lt_one)
  have hc (x) : φ (of x) = constantCoeff x := residue_of _ _
  have hf' : f (φ (of T.α)) = 0 := by
    rw [hc,Tile.α,map_sub,map_mul,map_natCast,ZeroCast.eq_zero,
      WittVector.constantCoeff_apply,WittVector.teichmuller_coeff_zero,
      map_sub,map_mul,map_zero,hf,zero_mul,sub_self]
  have hw := map_dvd f (map_dvd φ (wash_lower good hg ha hd hd' co ht hp hp' hr h))
  rw [hf',zero_dvd_iff] at hw
  have he (x) : φ (lower (le_self_add.trans h) x) =
      residue (zero_lt_one.trans_le (le_self_add.trans h)) x := by
    unfold φ; rw [residue_eq,coeff_lower,residue_eq]
  simpa only [map_sub,sub_eq_zero,map_mul,lower_of,hc,he,WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero] using hw

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
