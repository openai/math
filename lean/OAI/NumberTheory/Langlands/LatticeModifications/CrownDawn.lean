module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
Arbitrary finite standard tags over our field. Recover signets by
issuing with finite precision. No density theorem needed: rational
value group and matching residue captures the leading monomial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands

open Wall


open Polynomial Filter _root_.Topology

namespace Wall.FieldOver

variable {G : Ground} (K : FieldOver G) {q : ℚ} (hq : 0 < q)

def sipCore (q : ℚ) (hq : 0 < q) : unitBall K.K :=
  ⟨K.scale q, by
    change ‖_‖ ≤ (1 : ℝ)
    rw [K.norm_scale, ← pRad_zero G.p]
    rw [pRad_le_pRad]; exact_mod_cast hq.le⟩

def sip (n : ℕ) : unitBall K.K :=
  K.sipCore (n.factorial : ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr n.factorial_pos))

theorem sip_ne (n : ℕ) : K.sip n ≠ 0 :=
  fun h => K.scale_ne_zero _ (congrArg Subtype.val h)

theorem sip_lt (n : ℕ) : ‖K.sip n‖ < 1 := by
  change ‖K.scale _‖ < _
  rw [K.norm_scale, ← pRad_zero G.p]
  rw [pRad_lt_pRad]
  simpa using n.factorial_pos

theorem sip_lim : Tendsto (fun n => ‖K.sip n‖) atTop (𝓝 1) := by
  have hn : Tendsto Nat.factorial atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    obtain rfl | hp := Nat.eq_zero_or_pos n
    · exact Nat.zero_le _
    exact Nat.le_of_dvd n.factorial_pos (Nat.dvd_factorial hp le_rfl)
  have hi : Tendsto (fun n : ℕ => (n.factorial : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  change Tendsto (fun _ => ‖K.scale _‖) _ _
  simp_rw [K.norm_scale, pRad, Rat.cast_inv, Rat.cast_natCast]
  have hp : G.p.Prime := Fact.out
  simpa using (tendsto_const_nhds (x := (G.p : ℝ))).rpow hi.neg
    (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))

private theorem auxpow (x : ℚ) (m : ℕ) : K.scale x ^ m = K.scale (m * x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, K.scale_add]

theorem sip_pow : ∀ᶠ n in atTop, ∃ e : ℕ+, K.sip n ^ (e : ℕ) = K.sipCore q hq := by
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨m, hm⟩ := Nat.dvd_factorial q.den_pos hn
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h =>
    n.factorial_pos.ne' (hm.trans (by rw [h, mul_zero]))
  have hn0 := Rat.num_pos.mpr hq
  refine ⟨⟨q.num.toNat * m, Nat.mul_pos (by omega) hm0⟩, Subtype.ext ?_⟩
  change K.scale _ ^ (q.num.toNat * m) = K.scale q
  rw [K.auxpow, hm, Nat.cast_mul, Nat.cast_mul,
    show (↑q.num.toNat : ℚ) = ↑q.num by exact_mod_cast Int.toNat_of_nonneg hn0.le,
    ← div_eq_mul_inv, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hm0.ne'),
    Rat.num_div_den]

variable {z : Tag G.p K.K}

/-- Relative to one positive depth of interest, finite-precision lock
on a sufficiently fine trait. Also controls the polynomial's coefficient
at that depth if the tag is at least that deep. -/
theorem sip_lock (std : ∃ x hx, z = Tag.standard G.p x hx) :
    ∀ᶠ n in atTop, ∀ e : ℕ+, K.sip n ^ (e : ℕ) = K.sipCore q hq →
      ∃ y : G.k[X], ∃ d : ℕ+, y.eval 0 = 0 ∧ lockAt K z (K.sip n) y (some d) ∧
        (‖z.α.coeff 0‖ ≤ pRad G.p q →
         X ^ (e : ℕ) ∣ y ∧ (e : ℕ) < (d : ℕ) ∧ (y.coeff e = 0 ↔ ‖z.α.coeff 0‖ < pRad G.p q)) := by
  obtain ⟨x, hx, rfl⟩ := std
  have eq : (Tag.standard G.p x hx).α.coeff 0 = -x := K.coeff0_adjust x
  have eq' : ‖K.sipCore q hq‖ = pRad G.p q := K.norm_scale q
  simp_rw [eq, norm_neg, ← eq']
  by_cases h : ‖x‖ ≤ ‖K.sipCore q hq‖
  swap
  · filter_upwards [K.sip_lim.eventually (Ioi_mem_nhds hx)] with n hn
    intro e _
    refine ⟨0, 1, eval_zero, ?_, fun hx => (h hx).elim⟩
    obtain ⟨w, hw⟩ := unitBall.dvd_iff_norm_le.mpr (le_of_lt hn)
    refine ⟨w, ?_⟩
    simp [Tag.standard, hw, Precision.power]
  obtain ⟨y, hy⟩ := unitBall.dvd_iff_norm_le.mpr h
  let a := K.residue y
  let c := algebraMap G.k (unitBall K.K) a
  have herr : ‖y - c‖ < 1 := K.residue_eq.mp rfl
  filter_upwards [K.sip_lim.eventually (Ioi_mem_nhds herr)] with n hn
  intro e he
  refine ⟨C a * X ^ (e : ℕ), ⟨_, Nat.succ_pos (e : ℕ)⟩,
    by simp, ?_, fun _ => ⟨dvd_mul_left .., Nat.lt_succ_self _, ?_⟩⟩
  · obtain ⟨w, hw⟩ := unitBall.dvd_iff_norm_le.mpr (le_of_lt hn)
    refine ⟨w, ?_⟩
    unfold Tag.standard
    dsimp only
    congr 2
    rw [map_mul, aeval_C, map_pow, aeval_X]
    change x = c * K.sip n ^ (e : ℕ) + K.sip n ^ ((e : ℕ)+1) * w
    rw [hy, pow_succ, he, mul_assoc, ← hw, mul_sub]
    ring
  · have pos : 0 < ‖K.sipCore q hq‖ := eq'.symm ▸ pRad_pos _ _
    rw [coeff_C_mul_X_pow, ite_eq_left rfl, hy, norm_mul, mul_lt_iff_lt_one_right pos]
    exact K.residue_eq_zero

end Wall.FieldOver

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace Rise

variable {l : S.Scope p} {I : Type}

private theorem pick_q (u : l.Quake) (std : u.Standard) (div : u.Divided) :
    ∃ q : ℚ, 0 < q ∧ (u.shape.Ordinary ∨ ∃ x y, u.shape.Adjacent x y ∧
      ‖(u.tag (.inl x)).α.coeff 0‖ ≠ ‖(u.tag (.inl y)).α.coeff 0‖ ∧
      max ‖(u.tag (.inl x)).α.coeff 0‖ ‖(u.tag (.inl y)).α.coeff 0‖ = pRad p q) := by
  rcases div with o | ⟨x,y,a,ne⟩
  · exact ⟨1, one_pos, Or.inl o⟩
  let r (j) := ‖(u.tag (.inl j)).α.coeff 0‖
  obtain ⟨j, eq⟩ : ∃ j, max (r x) (r y) = r j :=
    (le_total ..).elim (fun h => ⟨y, max_eq_right h⟩) fun h => ⟨x, max_eq_left h⟩
  have pos : 0 < r j := by
    rw [← eq]; rcases lt_or_gt_of_ne ne with h|h
    · exact lt_max_iff.mpr (.inr ((norm_nonneg _).trans_lt h))
    · exact lt_max_iff.mpr (.inl ((norm_nonneg _).trans_lt h))
  obtain ⟨v, hv, ev⟩ := std (.inl j)
  have eqv : r j = ‖v‖ := by
    unfold r; rw [ev]
    exact (congrArg norm (l.field.coeff0_adjust v)).trans (norm_neg _)
  have pos' : 0 < ‖(v : l.field.K)‖ := eqv ▸ pos
  obtain ⟨q,hq⟩ := l.field.value (norm_pos_iff.mp pos')
  refine ⟨q, ?_, .inr ⟨x,y,a,ne,eq.trans (eqv.trans hq)⟩⟩
  have : pRad p q < pRad p 0 := hq ▸ (pRad_zero p).symm ▸ hv
  exact_mod_cast pRad_lt_pRad.mp this

variable [Finite I] {g : Rise l I} (z : g.Tags)
  (std : ∀ i, (g.quake z i).Standard)
  (div : ∀ i, (g.quake z i).Divided)

include std div

theorem sip_signet :
    ∀ᶠ n in atTop, ∃ b : Signet l I, b.t = l.field.sip n ∧
      b.Fits z ∧ b.Opens g ∧ b.FiniteTest := by
  choose q hq hd using fun i => pick_q _ (std i) (div i)
  filter_upwards [eventually_all.mpr fun i => l.field.sip_pow (hq i),
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      l.field.sip_lock (hq i) (std i j)] with n pows locks
  choose e he using pows
  choose y d van lock near using fun i j => locks i j _ (he i)
  let b : Signet l I := ⟨_, l.field.sip_ne n, l.field.sip_lt n,
    y, van, fun i j => some (d i j)⟩
  refine ⟨b, rfl, lock, ?_, fun _ _ => rfl⟩
  intro i
  rcases hd i with o | ⟨x,w,a,ne,m⟩
  · exact .inl o
  have ⟨leX,leW⟩ := max_le_iff.mp m.le
  obtain ⟨ax,bx,cx⟩ := near i (.inl x) leX
  obtain ⟨aw,bw,cw⟩ := near i (.inl w) leW
  refine .inr ⟨x,w,e i,a,ax,aw,?_,?_,?_⟩
  · intro eqc
    change (y _ _).coeff (e i) = (y _ _).coeff (e i) at eqc
    rw [eqc, cw] at cx
    rcases lt_or_gt_of_ne ne with h|h
    · exact (max_lt (h.trans_le leW) (cx.mpr (h.trans_le leW))).ne m
    · exact (max_lt (cx.mp (h.trans_le leX)) (h.trans_le leX)).ne m
  · intro _ eq
    obtain rfl := Option.some.inj eq
    exact bx
  · intro _ eq
    obtain rfl := Option.some.inj eq
    exact bw

theorem issue_signet : ∃ b : Signet l I, b.Fits z ∧ b.Opens g ∧ b.FiniteTest := by
  obtain ⟨_, b, _, h⟩ := (sip_signet z std div).exists
  exact ⟨b, h⟩

end Rise

namespace Signet

/-- The residual trait with precision one. -/
def residual (l : S.Scope p) (I : Type) (n : ℕ) : Signet l I :=
  ⟨_, l.field.sip_ne n, l.field.sip_lt n, 0, fun _ _ => eval_zero, fun _ _ => some 1⟩

variable (l : S.Scope p) {I : Type}

theorem fits_residual [Finite I] (z : I → S.clock.Panel → StringTag p)
    (std : ∀ i j, ∃ x hx, z i j = Tag.standard p x hx) :
    ∀ᶠ n in atTop, (residual l I n).Fits z := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨x,hx,e⟩ := std i j
  filter_upwards [l.field.sip_lim.eventually (Ioi_mem_nhds hx)] with n hn
  rw [e]
  obtain ⟨w, hw⟩ := unitBall.dvd_iff_norm_le.mpr (le_of_lt hn)
  refine ⟨w, ?_⟩
  simp [Tag.standard, hw, residual, Precision.power]

theorem depth_residual (I : Type) : Tendsto (fun n => (residual l I n).depth) atTop (𝓝 0) := by
  simpa [depth,residual] using (l.field.sip_lim.log one_ne_zero).neg

end Signet

end OAI.NumberTheory.Langlands.LatticeModifications
