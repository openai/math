module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Ramp

/-!
# Operating the sampler with prescribed sticker pairs

Activation interface.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign Trial Sampling _root_.Topology
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {s : w.Face} {a : Trial w}

abbrev Piece.Sampler (w : Piece l) (s : w.Face) :=
  Booth w.setting.plaques (w.sheet s).Strings

structure Fit (h : w.Label s) : Prop where
  steady : ∃ c, (w.lens s).Steady c
  regular : ∃ c, h.Regular (w.sheet s).ball c
  trap : (w.lens s).Trap h

structure Drill (T : w.Sampler s) (h g : w.Label s) (t : ℝ) : Prop where
  left : Fit h
  right : Fit g
  pos : 0 < t
  ball : T.ball = (w.sheet s).ball
  flashes : (w.lens s).Flashes T h g t

/-- Run at margin μ. -/
structure Margin (M : Ramp a) (T : w.Sampler s) (h g : w.Label s)
    (t ε μ : ℝ) : Prop extends Drill T h g t where
  err : 0 < ε
  room : 0 < μ
  steady : (w.lens s).Steady μ⁻¹
  proper : h.Regular (w.sheet s).ball μ⁻¹
  comparator : g.Regular (w.sheet s).ball μ⁻¹
  gap : M.d ≤ μ⁻¹
  shot (ξ) : ξ ≤ μ → (w.lens s).Shot T h g t ε ξ μ

variable {h g : w.Label s} {T : w.Sampler s} {t : ℝ}

lemma Fit.large (f : Fit h) :
    ∀ᶠ c in atTop, (w.lens s).Steady c ∧ h.Regular (w.sheet s).ball c := by
  obtain ⟨u, v⟩ := f.steady
  obtain ⟨z, r⟩ := f.regular
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop z] with c uc zc
  exact ⟨⟨v.harbor, v.bounded, fun x y hy =>
    v.plateau x y ((w.sheet s).antitone_ball x uc hy)⟩,
    {r with plateau := fun d le => r.plateau d (zc.trans le)}⟩

lemma Drill.margin (d : Drill T h g t) (M : Ramp a) (ε) (he : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] 0, Margin M T h g t ε μ := by
  obtain ⟨ξ₀, hx, ν, hv, shot⟩ := d.flashes ε he
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually d.left.large,
    tendsto_inv_nhdsGT_zero.eventually d.right.large,
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop M.d),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hv)]
    with μ ⟨st, hh⟩ ⟨_, gg⟩ gap mp mx mv
  refine ⟨d, he, mp, st, hh, gg, gap, fun ξ xm α W c wavy cap ch => ?_⟩
  obtain ⟨b, low, tape, y, hy⟩ := shot α W c wavy cap ch
  exact ⟨b, low.trans (neg_le_neg mv), tape, y,
    hy.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left (xm.trans mx) _) d.pos.le)⟩

lemma Fit.capped (f : Fit h) : Capped h.atD :=
  let ⟨_, r⟩ := f.regular
  r.bounded.imp fun _ hu _ _ => (le_abs_self _).trans (hu _ _)

variable {A : Type*} [Preorder A] {P : Surface a.Sky A}

/-- Activation: face clearance and lag with uniform margins. -/
structure Hot (P : Surface a.Sky A) : Prop where
  expand {s : w.Face} {h : w.Label s} (fit : Fit h) {z}
    (yes : (a.roll home s).Strikes P z h.atD) :
    (a.roll (a.face s) s).Strikes P z h.atD
  tuned {s : w.Face} {M : Ramp a} {T : w.Sampler s} {h g t ε μ} :
    Margin M T h g t ε μ →
      (M.wharf s P).Tuned (pier T) h.atD g.atD t ε μ

lemma Hot.toll (hot : Hot P) (M : Ramp a) (d : Drill T h g t) :
    (M.wharf s P).TollLaw (pier T) h.atD g.atD t :=
  fun ε he =>
    let ⟨μ, m⟩ := (d.margin M ε he).exists
    ⟨μ, m.room, hot.tuned m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
