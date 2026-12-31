module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig.Chord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Deterministic beat at each evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig
open ArithmeticIntersections Fwd Pose _root_.MeasureTheory Set Filter
open scoped Ac InnerProductSpace Topology
open scoped Classical
open Arith

def cellHom {C : Ac} {S T : RawPP C} (f : S.Hom T) (X : C) :
    BoundedLatticeHom (S.pred X) (T.pred X) where
  toFun := f.app
  map_inf' := f.app_inf
  map_sup' := f.app_sup
  map_top' := f.app_top
  map_bot' := f.app_bot

variable (g : Gig)

/-- Wheel reading, instantiated on slot at depth window [0,r]. -/
def wheel (p : g.t.good) (B : g.t.Frame g.L) (w r : ℝ) :
    BoundedLatticeHom (g.D.wheel p).Single (Sb (g.B.P.reduce p 0 r (g.T.S B w).obj)) :=
  cellHom (g.s.localAt p B w 0 r) Packet.Mat.one

lemma le : g.t.L ≤ g.L := by linarith [g.len, g.t.L_pos]

def solo : g.t.Frame g.L :=
  ⟨⟨⟨0, g.t.L, g.t.L_pos, by simpa using g.le⟩, _, inv_pos.mpr g.t.L_pos⟩,
    by change g.t.L - 0 < _; linarith [g.t.L_pos]⟩

lemma solo_mass : g.solo.val.mass = 1 := by
  change (g.t.L)⁻¹ * (g.t.L - 0) = _
  simp [g.t.L_pos.ne']

abbrev Eval (p : Nat.Primes) := (g.B.P.place p).Eval

variable (p : g.t.good)

def beatSlot := g.wheel p g.solo 0 1 (g.beat p)

def bit (e : g.Eval p) := e.len (g.beatSlot p).obj

lemma bit_meas : Measurable (g.bit p) :=
  (Place.Eval.continuous_len _ _).measurable

lemma bit_integrable : Integrable (g.bit p) (g.B.P.place p).law :=
  (g.B.P.place p).integrable_len _

lemma bit_mean : ∫ e, g.bit p e ∂(g.B.P.place p).law = rk (g.beat p) := by
  have loc := (g.B.P.place p).isLocal_reduce 0 1 (g.T.S g.solo 0).obj
  have a := (g.B.P.place p).integral_len (loc.of_monic (g.beatSlot p).incl_monic)
  refine a.trans ?_
  have b := g.laws.length p (g.beat p) g.solo 0 zero_le_one
  simpa only [g.solo_mass, g.one, sub_zero, mul_one] using! b

lemma bit_eq (e : g.Eval p) :
    (g.bit p e = 0 ∨ g.bit p e = 1) ∧
    ∀ B w {r : ℝ}, 0 ≤ r →
      e.len (g.wheel p B w r (g.beat p)).obj = g.bit p e * (r * B.val.mass) := by
  obtain ⟨b,h,equ⟩ := g.pins p (g.beat p) (g.event p 1 _) (g.beat_sync p) e
  have he : g.bit p e = b := by
    simpa only [g.solo_mass, g.one, sub_zero, mul_one] using! equ g.solo 0 0 1 zero_le_one
  rw [he]
  exact ⟨h, fun B w {_} hr => by simpa only [sub_zero, g.one, one_mul] using! equ B w _ _ hr⟩

def response (p : Nat.Primes) (e : g.Eval p) : ℂ :=
  if h : p ∈ g.t.good then if g.bit ⟨p,h⟩ e = 0 then g.off p else 1
  else 1

lemma response_eq (e : g.Eval p) :
    g.response p e = if g.bit p e = 0 then g.off p else 1 :=
  dite_eq_left p.property

lemma response_meas : Measurable (g.response p) := by
  rw [funext (g.response_eq p)]
  exact Measurable.ite (measurableSet_eq_fun (g.bit_meas p) measurable_const)
    measurable_const measurable_const

lemma response_real (e : g.Eval p) : (starRingEnd ℂ) (g.response p e) = g.response p e := by
  rw [g.response_eq p]
  split <;> simp [off]

lemma wheel_zero (e : g.Eval p) (B : g.t.Frame g.L) (w : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    e.len (g.wheel p B w r ((g.chord p 1).cell {z | g.K z.1 z.2 ≠ g.response p e})).obj = 0 := by
  let φ := g.wheel p B w r
  have loc := (g.B.P.place p).isLocal_reduce 0 r (g.T.S B w).obj
  let k := e.subrank loc
  have eb : k (φ (g.beat p)) = g.bit p e * (r * B.val.mass) := (g.bit_eq p e).2 B w hr
  rw [g.response_eq p]
  split
  · apply le_antisymm _ (e.len_nonneg _)
    refine (k.mono (OrderHomClass.monotone φ (g.miss_off p))).trans ?_
    rw [eb, ‹g.bit p e = 0›, zero_mul]
  · apply le_antisymm _ (e.len_nonneg _)
    refine (k.mono (OrderHomClass.monotone φ (g.miss_one p))).trans ?_
    have top : k ⊤ = r * B.val.mass := by
      have mass : g.B.R.rk (g.T.S B w).obj = B.val.mass := by
        rw [← Bundle.rank_eq_rk, g.tv.rankS, g.one, one_mul]
      rw [show k ⊤ = _ from e.subrank_top loc, e.len_reduce, mass]
      simp [width, hr]
    have bot : k ⊥ = 0 := e.subrank_bot loc
    have m := k.mod (φ (g.beat p)) (φ (g.pause p))
    have cp := (g.beat_pause p).map φ
    have one := (g.bit_eq p e).1.resolve_left ‹_›
    rw [cp.inf_eq_bot, cp.sup_eq_top, top, bot, eb, one, one_mul] at m
    exact le_of_eq (add_left_cancel m.symm)

lemma response_mean (f : ℂ → ℝ) :
    ∫ e, f (g.response p e) ∂(g.B.P.place p).law =
      ∫ z, f (g.K z.1 z.2) ∂(g.chord p 1).measure := by
  let a := f (g.off p)
  let d := f 1 - a
  have r (e) : f (g.response p e) = a + g.bit p e * d := by
    rw [g.response_eq]
    rcases (g.bit_eq p e).1 with h|h <;> simp [h, a, d]
  have l : ∀ᵐ z ∂(g.chord p 1).measure,
      f (g.K z.1 z.2) = a + (diagonal g.A).indicator (fun _ => d) z := by
    rw [ae_iff_of_countable]
    rintro ⟨x,y⟩ h
    have hz : (g.chord p 1).cell {(x,y)} ≠ ⊥ := by
      intro h'
      apply h
      rw [PMeter.measure_apply _ (g.meas _), h', sub_self, ENNReal.ofReal_zero]
    rw [g.K_rule p (g.play p 1 _ _ hz).1]
    by_cases e : x = y <;> simp [indicator, e, a, d]
  rw [funext r, integral_add (integrable_const _) ((g.bit_integrable p).mul_const _),
    integral_mul_const, g.bit_mean, integral_congr_ae l,
    integral_add (integrable_const _) ((integrable_const d).indicator (g.meas _)),
    integral_indicator (g.meas _), setIntegral_const, g.chord_real]
  simp [beat]

/-- Extend short-window limits without endpoint conventions, by subtracting overlap. -/
lemma horizon_of_short {U : Set Nat.Primes} {F : Filter ℤ} {L c : ℝ}
    {f : Nat.Primes → ℝ} (hL : 0 < L)
    (short : ∀ a b, a < b → b - a ≤ L →
      Tendsto (fun n => ∑ p ∈ primesIn U a b n, f p) F (𝓝 ((b-a)*c)))
    (a b) (h : a < b) :
    Tendsto (fun n => ∑ p ∈ primesIn U a b n, f p) F (𝓝 ((b-a)*c)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * (b-a) / L)
  have le : b-a ≤ L + k * L/2 := by
    linarith [(div_lt_iff₀ hL).mp hk]
  clear hk
  induction k generalizing b with
  | zero => exact short _ _ h (by simpa using le)
  | succ k ih =>
    by_cases hs : b-a ≤ L
    · exact short _ _ h hs
    let x := b - L
    let y := b - L/2
    have ax : a < x := by unfold x; linarith
    have xy : x < y := by unfold x y; linarith
    have yb : y < b := by unfold y; linarith
    have l := ih y (ax.trans xy) (by dsimp [y]; push_cast at le; linarith)
    have r := short x b (xy.trans yb) (by unfold x; linarith)
    have m := short x y xy (by unfold x y; linarith)
    rw [show (b-a)*c = (y-a)*c + (b-x)*c - (y-x)*c by ring]
    apply ((l.add r).sub m).congr
    intro n
    have u : primesIn U a y n ∪ primesIn U x b n = primesIn U a b n := by
      ext p
      simp only [Finset.mem_union, mem_primesIn, mem_Ioo]
      grind
    have i : primesIn U a y n ∩ primesIn U x b n = primesIn U x y n := by
      ext p
      simp only [Finset.mem_inter, mem_primesIn, mem_Ioo]
      grind
    rw [← Finset.sum_union_inter, i, u, add_sub_cancel_right]

lemma iid (a b) (h : a < b) (f : ℂ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∑ p ∈ primesIn g.t.good a b n,
        weightP p * ∫ e, f (g.response p e) ∂(g.B.P.place p).law)
      g.song.probe (𝓝 ((b-a) * ∫ z, f z ∂((g.σ.prod g.σ).map (fun z => g.K z.1 z.2)))) := by
  let := Fintype.ofFinite g.A
  rw [integral_map (measurable_of_finite _).aemeasurable hf.aestronglyMeasurable,
    integral_fintype (Integrable.of_finite), Finset.mul_sum]
  let mass (z : g.A × g.A) (p : Nat.Primes) :=
    if hp : p ∈ g.t.good then (g.chord ⟨p,hp⟩ 1).measure.real {z} else 0
  have lim (z : g.A × g.A) :
      Tendsto (fun n => ∑ p ∈ primesIn g.t.good a b n, weightP p * mass z p)
        g.song.probe (𝓝 ((b-a)*(g.σ.prod g.σ).real {z})) := by
    rcases z with ⟨x,y⟩
    apply horizon_of_short g.t.L_pos _ _ _ h
    rw [← singleton_prod_singleton]
    have e : (g.σ.prod g.σ).real ({x} ×ˢ {y}) = g.σ.real {x} * g.σ.real {y} := by
      simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rw [e, g.σ_atom, g.σ_atom]
    apply g.song.iid
    intro p
    unfold mass
    rw [dite_eq_left p.property, g.chord_real, g.chord_atom]
  simp_rw [smul_eq_mul, ← mul_assoc (b-a)]
  have sum := tendsto_finsetSum Finset.univ (fun z _ => (lim z).mul_const (f (g.K z.1 z.2)))
  apply sum.congr
  intro n
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have w := ((mem_primesIn ..).mp hp).1
  rw [g.response_mean ⟨p,w⟩, integral_fintype (Integrable.of_finite), Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by simp [mass, w, mul_assoc]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Gig
