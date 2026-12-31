module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Variance
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Ready.Fuel
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Panels
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Selecting the ignition

Find a cheap drive that lights the next plate.
Choose near maximal extent subject to an invariant (nonpositive
penalized variance potential); test adding the next plate at each
threshold; integrate, using the packet winding budget.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Ready

open MeasureTheory.Langlands

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}

open _root_.MeasureTheory

/-! ## Invariant -/

structure State (k : Knobs) (E : Engine F P) (b : Plate)
    (D : (F.slot (b.X K .high)).Cut P.core) (v : ℝ) : Prop where
  high : High k b
  base : b.lo = k.T
  fuse : Fuse k F P b D
  pos : 0 ≤ v
  voucher : E.xi (P.expand D) ≤ ↑v
  balance : phi k E D + k.β * (b.X K .high).mass + k.z * v ≤ 0

variable [Fintype K.G] {b L : Plate}
  {D : (F.slot (b.X K .high)).Cut P.core} {v : ℝ}
  (h : Ready k E q)
include h

theorem bound (s : State k E b D v) :
    k.β * (b.X K .high).mass + k.z * v ≤ (k.α*k.B)^2 := by
  have lower := h.phi_lower (h.drive s.high s.fuse) (s.high.mass h.toTune)
  linarith only [lower, s.balance]

theorem room (s : State k E b D v) : b.hi + k.ℓ ≤ k.T + 1/10 := by
  have e := le_trans ((le_add_of_nonneg_right (mul_nonneg h.z.le s.pos)).trans
    (h.bound s)) h.reach
  have size := (s.high.ν (K := K) h.toTune).1.trans ((mul_le_mul_iff_right₀ h.beta).mp e)
  have len := (mul_le_mul_iff_left₀ h.s).mp size
  linarith only [len, h.short, s.base]

theorem cheap (s : State k E b D v) : E.budget D ≤ ↑k.budget := by
  let X := b.X K .high
  have v_le : v ≤ (k.α*k.B)^2 / k.z := by
    rw [le_div_iff₀ h.z, mul_comm]
    exact (le_add_of_nonneg_left (mul_nonneg h.beta.le X.mass_nonneg)).trans (h.bound s)
  have m := s.high.mass (K := K) h.toTune
  have u := s.high.μ (K := K) (s := .high) h.toTune
  have f := s.voucher
  rw [Engine.xi, EReal.sub_le_iff_le_add (by simp) (by simp),
    lenν_eq h.slot rfl, ← EReal.coe_add] at f
  apply (add_le_add f le_rfl).trans
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_assoc]
  have p : X.mass * rk (P.expand D) ≤ k.s :=
    (mul_le_of_le_one_right X.mass_nonneg ((F.slot X).rk_le_one _)).trans m
  exact add_le_add v_le (add_le_add
    (mul_le_mul_of_nonneg_left p (Profile.mass_nonneg _)
      |>.trans (mul_le_mul_of_nonneg_right u h.s.le))
    (mul_le_mul m u (Profile.mass_nonneg _) h.s.le))

theorem pick :
    ∃ b D v, State k E b D v ∧
      ∀ b' D' v', State k E b' D' v' → b'.hi < b.hi + k.ℓ := by
  let A : Set ℝ := {x | ∃ b D v, State k E b D v ∧ x = b.hi}
  have start : A.Nonempty := by
    let b : Plate := ⟨k.T, k.T, k.a⟩
    have g : High k b := ⟨le_rfl, le_rfl, le_add_of_nonneg_right (by norm_num), rfl⟩
    have f : Fuse k F P b ⊥ := .start g rfl
    have z := g.mass_zero (K := K) h.toTune rfl
    refine ⟨_, b, ⊥, 0, ⟨g, rfl, f, le_rfl, ?_, ?_⟩, rfl⟩
    · rw [Engine.xi, lenν_eq h.slot rfl, z]
      simp [Palette.expand, Engine.fee]
    · simp [h.phi_zero (h.drive g f) z, z]
  have bd : BddAbove A := ⟨_, by rintro _ ⟨b,D,v,s,rfl⟩; exact s.high.hi⟩
  obtain ⟨x,⟨b,D,v,s,rfl⟩,hx⟩ := exists_lt_of_lt_csSup start (sub_lt_self (sSup A) h.l)
  refine ⟨b,D,v,s, fun b' D' v' s' => ?_⟩
  exact lt_of_le_of_lt (le_csSup bd ⟨b',D',v',s',rfl⟩) (sub_lt_iff_lt_add.mp hx)

/-- Slope inequality at every threshold of the next cell. -/
theorem threshold (s : State k E b D v)
    (max : ∀ b' D' v', State k E b' D' v' → b'.hi < b.hi + k.ℓ)
    (cell : Cell k L) (adj : b.hi = L.lo) (t : ℝ) :
    let W := (fuel k F P L).ge t
    ∀ w : ℝ, E.fee (P.expand W) ≤ ↑w →
      0 ≤ (L.X K .high).mass * (slope k E D W + k.β) + k.z * w := by
  intro W w hw
  let b' : Plate := ⟨b.lo, L.hi, k.a⟩
  let X := b.X K .high
  let Y := L.X K .high
  let Z := b'.X K .high
  have g : High k b' :=
    ⟨s.high.lo, s.high.le.trans (adj.le.trans cell.le), cell.hi, rfl⟩
  have ae : ∀ᵐ z ∂K.κ, Z.thick z = X.thick z + Y.thick z := by
    refine .of_forall fun z => ?_
    simp only [Z,X,Y, thick_apply, b', s.high.age, cell.age, Set.mem_Ioc, adj]
    rcases lt_or_ge L.lo z.1.toAdd with hl|hl
    · have h1 := lt_of_le_of_lt (s.high.le.trans adj.le) hl
      simp [hl, hl.not_ge, h1]
    · simp [hl, hl.trans cell.le, hl.not_gt]
  obtain ⟨D',glue⟩ := Glue.make h.slot (by rfl) (by rfl) (bands_apart adj.le _ _) ae D W
  have hi : b'.hi = b.hi + k.ℓ := by change L.hi = _; linarith only [adj, cell.width]
  have f : Fuse k F P b' D' :=
    .step s.fuse cell g (by rw [hi]; dsimp [b']; ring) t glue.extend
  have off := cell.off h.sky adj.le
  have w0 : 0 ≤ w :=
    EReal.coe_nonneg.mp ((h.law.nonneg off.regular off.short _).trans hw)
  by_contra! bad
  refine (max b' D' (v+w) ⟨g, s.base, f, add_nonneg s.pos w0, ?_, ?_⟩).ne hi
  · rw [EReal.coe_add]
    apply ((glue.push P.corePort).xi h.slot h.law.toFeeLaw (h.sky.regular _ _)
      off.regular (h.sky.regular _ _) g.short rfl).trans
    apply add_le_add s.voucher
    rw [Engine.xi, EReal.sub_le_iff_le_add (by simp) (by simp), lenν_eq h.slot rfl]
    exact hw.trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr
      (mul_nonneg (Profile.mass_nonneg _) (mul_nonneg Y.mass_nonneg (rk_nonneg _)))))
  · have step := h.phi_step (h.drive s.high s.fuse) (h.drive_fuel cell.toHigh t) (h.drive g f)
      glue off (cell.pos h.toTune)
    change phi k E D' - _ ≤ Y.mass * slope k E D W at step
    rw [glue.mass]
    linarith only [bad, step, s.balance]

/-! ## Averaging -/

omit h in
theorem voucher_integral {μ : Measure ℝ} {g : ℝ → ℝ} {x z p : ℝ} {f : ℝ → EReal}
    (hz : 0 < z) (hg : AddsTo μ g x) (hf : eIntegral μ f ≤ ↑p)
    (pointwise : ∀ᵐ t ∂μ, ∀ w : ℝ, f t ≤ ↑w → 0 ≤ g t + z*w) :
    0 ≤ x + z*p := by
  have le : eIntegral μ (fun t => ↑(-g t / z)) ≤ eIntegral μ f := by
    apply eIntegral_mono_ae
    filter_upwards [pointwise] with t ht
    by_contra! bad
    obtain ⟨w,fw,wb⟩ := EReal.lt_iff_exists_real_btwn.mp bad
    linarith only [ht w fw.le, (lt_div_iff₀ hz).mp (EReal.coe_lt_coe_iff.mp wb)]
  have v := hg.neg.div_const z
  rw [eIntegral_coe v.integrable, v.eq] at le
  linarith only [(div_le_iff₀ hz).mp (EReal.coe_le_coe_iff.mp (le.trans hf))]

theorem average (s : State k E b D v)
    (max : ∀ b' D' v', State k E b' D' v' → b'.hi < b.hi + k.ℓ)
    (cell : Cell k L) (adj : b.hi = L.lo) :
    let Y := L.X K .high
    let C := E.react D Y
    let N := (F.slot Y).play (cold k P)
    let U := trim k.B (fuel k F P L)
    0 ≤ C.pair U - C.mean * U.mean - k.α * N.pair U +
      2*k.B*(Y.mass + k.β) + k.z * k.price k.B k.ℓ / (k.ℓ*k.s) := by
  intro Y C N U
  let x := C.pair U - C.mean * U.mean - k.α * N.pair U +
    2*k.B*(Y.mass + k.β)
  have pos : 0 < Y.mass := cell.pos h.toTune
  have rank : rk (⊤ : (F.slot Y).Cut P.core) = 1 := by
    rw [Rack.rk_top]
    exact (h.slot.slot_rank _).mpr pos
  have mean : N.mean = 0 := by
    simp [N, h.cold_mean]
  let μ := volume.restrict (Set.Ioc (-k.B) k.B)
  have int : AddsTo μ (fun t => slope k E D (U.ge t) + k.β) x := by
    have r := trim_range (fuel k F P L) h.b.le
    have lo := neg_nonpos.mpr h.b.le
    have span := neg_le_self h.b.le
    have g := ((pair_integral C U r lo h.b.le).sub
      ((mean_integral U r lo h.b.le).const_mul C.mean)).sub
      ((pair_integral N U r lo h.b.le).const_mul k.α)
    rw [rank, mean] at g
    convert! (g.add (const_integral span Y.mass)).add (const_integral span k.β) using 1
    dsimp only [x]
    ring
  have cost : E.cost (-k.B) k.B ((F.slot Y).run P.corePort (fuel k F P L)) ≤
      ↑(k.price k.B k.ℓ) :=
    (h.wind.packet L (cell.ok h.toTune) _ _ h.radius h.l
      (h.short.trans (by norm_num))).trans
      (EReal.coe_le_coe_iff.mpr (cell.price h.toTune h.b.le _))
  have e : 0 ≤ Y.mass * x + k.z * k.price k.B k.ℓ := by
    apply voucher_integral h.z (int.const_mul Y.mass) cost
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Rack.ge_run, trim_ge _ ht]
    exact h.threshold s max cell adj t
  have le : -x ≤ k.z * k.price k.B k.ℓ / (k.ℓ*k.s) := by
    refine le_trans (b := k.z * k.price k.B k.ℓ / Y.mass) ?_ ?_
    · exact (le_div_iff₀ pos).mpr (by linarith only [e])
    · exact div_le_div_of_nonneg_left
        (mul_nonneg h.z.le (h.price h.b h.l).le) (mul_pos h.l h.s) (cell.weight h.toTune).1
  exact neg_le_iff_add_nonneg'.mp le

theorem light (s : State k E b D v)
    (max : ∀ b' D' v', State k E b' D' v' → b'.hi < b.hi + k.ℓ)
    (cell : Cell k L) (adj : b.hi = L.lo) :
    Spark k E b D L := by
  let X := b.X K .high
  let Y := L.X K .high
  let C := E.react D Y
  let N := (F.slot Y).play (cold k P)
  let N' := (F.slot Y).play P.cold
  let U := trim k.B (fuel k F P L)
  let G := L.display F .high P.x
  have gs : dist G 0 ≤ 1 := h.x_size L
  have rough := h.rough L
  have rank := (F.slot Y).rk_le_one (⊤ : (F.slot Y).Cut P.core)
  have flame := h.law.flame (h.drive s.high s.fuse) (cell.off h.sky adj.le)
  have cs : dist C 0 ≤ X.mass :=
    size_le C (flame.range.mono (neg_nonpos.mpr X.mass_nonneg) le_rfl) X.mass_nonneg rank
  have m : X.mass ≤ k.s := s.high.mass h.toTune
  have corr : C.pair U - C.mean * U.mean ≤ C.pair G + 2*k.s*k.roughness := by
    have mean : -U.mean ≤ dist U G := by
      have le := mean_lower U G rank
      rw [h.x_mean] at le
      linarith only [le]
    have cs' := cs.trans m
    have p := pair_err C U G
    have p' : dist C 0 * dist U G ≤ k.s*k.roughness :=
      mul_le_mul cs' rough dist_nonneg h.s.le
    have p'' : C.mean * -U.mean ≤ k.s*k.roughness := by
      rw [flame.mean (cell.pos h.toTune)]
      apply (mul_le_mul_of_nonneg_left mean (mul_nonneg X.mass_nonneg (rk_nonneg _))).trans
      exact mul_le_mul
        ((mul_le_of_le_one_right X.mass_nonneg ((F.slot X).rk_le_one D)).trans m)
        rough dist_nonneg h.s.le
    linarith only [p, p', p'']
  have cold : 1 - (Knobs.tail k.M k.B + k.B*k.roughness) ≤ N.pair U := by
    have cn : dist N 0 ≤ k.B := (play_size ..).trans h.cold_size
    have cd : dist N' N ≤ Knobs.tail k.M k.B :=
      (play_dist ..).trans (h.trial.sound.env_cold.tail k.M h.m.le)
    have p := pair_err_left N' N G
    rw [h.x_pair L cell] at p
    have q := pair_err N G U
    rw [dist_comm G U] at q
    linarith only [p, q, mul_le_mul cn rough dist_nonneg h.b.le,
      mul_le_mul cd gs dist_nonneg (Knobs.tail_pos _ h.b).le]
  have kick : k.α/2 ≤ C.pair G := by
    have avg := h.average s max cell adj
    dsimp only at avg
    have noise := h.noise
    unfold Knobs.noise at noise
    have le : Y.mass ≤ k.ℓ * (2*k.s) := (cell.weight h.toTune).2
    linarith only [avg, noise, corr, mul_le_mul_of_nonneg_left cold h.alpha.le,
      mul_le_mul_of_nonneg_left le h.b.le]
  exact ⟨s.high, s.fuse, cell, adj.le, h.cheap s, kick,
    kick.trans ((pair_le C G).trans ((mul_le_of_le_one_right dist_nonneg gs).trans cs))⟩

public theorem ignite : ∃ b D L, Spark k E b D L := by
  obtain ⟨b,D,v,s,max⟩ := h.pick
  let L : Plate := ⟨b.hi, b.hi+k.ℓ, k.a⟩
  have cell : Cell k L :=
    ⟨⟨s.high.lo.trans s.high.le, le_add_of_nonneg_right h.l.le, h.room s, rfl⟩,
      add_sub_cancel_left ..⟩
  exact ⟨b,D,L,h.light s max cell rfl⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Ready
