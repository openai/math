module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Lens
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Flare
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Two ways to shade: early agreement; or spell from interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open WeightMonodromy.Lift Polynomial

variable {p : Nat.Primes} {K : GField}
    {C : Crown p K.G} {i : K.G} {u : ClosureHom ℚ ℚ_[p]} {M : Model p}
variable {ι : Type} {A : inertia p → ι → ℤ_[p]} {m w c k H N : ℕ}

variable {Z : Type} [Lattice Z] [Ranked Z] [BT Z] [MetricSpace Z]

/-- A family of wands on a chart path. Times are the tone parameters.
We only use strict-unit arguments, though the upstream bounds are stronger. -/
structure Spell (ch : Chart A M m w c k H N) (Y : (Cp p)[X])
    (u : ClosureHom ℚ ℚ_[p]) (i : K.G)
    (J : Ink p Z) (o : Z) (m₀ : ℝ → Z) (r : K.G → ℝ → Z) (L : ℝ)
    (g : Ground p → ℝ → Z) : Prop where
  teeth (t : ℝ) : 0 ≤ t → Teeth J o (fun z => g z t)
  earlier {z} : ‖z‖ < 1 → Earlier o (g z)
  low {z t} : ‖z‖ < 1 → 0 ≤ t → t ≤ L*(logPrime p * (c+3)) → g z t = m₀ t
  high {z} : ‖z‖ < 1 →
    let x := ch.f.eval (Y.eval z.sharp)
    ∀ {h : ℕ}, k ≤ h → h ≤ H → 1 ≤ h → prodDist M.roots x ≤ radius p h →
      ∀ σ : inertia p, Nearest M.roots x ((σ : Gp p) • M.pi) →
        ∀ {t}, 0 ≤ t → t ≤ L*(logPrime p * (h+1)) →
          g z t = r (address u i σ) t

variable {J : Ink p Z} {o : Z} {m₀ : ℝ → Z} {r : K.G → ℝ → Z} {L : ℝ}

lemma shade_spell (hL : 0 < L) (hm : Earlier o m₀) (hr : ∀ j, Earlier o (r j))
    (hi : Indexed C u i M) (hA : CanLift A w c) (hmark : Marked A M m)
    (castSpell : ∀ {k H N} (ch : Chart A M m w c k H N) (Y : (Cp p)[X]),
      Lens ch Y → ∃ g, Spell ch Y u i J o m₀ r L g) :
    ∃ D, Shade C J o r L D := by
  have hp := logPrime_pos p
  obtain ⟨k,hk,hl⟩ := hA m M hmark
  have hk' : (c:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨logPrime p * (k+3),hr,
    logPrime p * (c+1),logPrime p * (c+3),m₀,
    by positivity, mul_lt_mul_of_pos_left (by linarith) hp,
    mul_le_mul_of_nonneg_left (by linarith) hp.le, hm,?_⟩
  intro x T hx ha hb
  obtain ⟨H,hH⟩ := exists_nat_gt (T/logPrime p)
  obtain ⟨N,⟨ch⟩⟩ := (hl H).exists
  obtain ⟨Y,hY,hf⟩ := lens hi ch hx (mul_lt_mul_of_pos_left (lt_add_one _) hp) ha
  obtain ⟨g,hg⟩ := castSpell ch Y hY
  have hT := hx.span_pos.trans hb
  refine ⟨_,_,hf,hg.teeth _ (mul_pos hL hT).le,?_⟩
  intro z hz
  rw [eval_comp]
  intro y hy hspan
  have hp' := mul_pos hL hy.span_pos
  rw [shorten,hg.earlier hz hp' (mul_le_mul_of_nonneg_left hspan.le hL.le)]
  refine ⟨fun h => hg.low hz hp'.le (mul_le_mul_of_nonneg_left h hL.le),?_⟩
  intro hs j hj
  obtain ⟨σ,rfl,hn⟩ := hi.nearest hj
  let h := ⌊C.span y / logPrime p⌋₊
  have hk : k + 3 ≤ h := Nat.le_floor (by push_cast; exact (le_div_iff₀' hp).mpr hs)
  have hh : (h:ℝ) ≤ C.span y / logPrime p := Nat.floor_le (div_pos hy.span_pos hp).le
  have hmax : h ≤ H := by
    exact_mod_cast hh.trans (((div_lt_div_iff_of_pos_right hp).mpr hspan).trans hH).le
  have hd : prodDist M.roots y ≤ radius p h := by
    rw [← hi.radius_eq,hy.radius_eq,lift_radius]
    exact Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀' hp).mp hh))
  apply hg.high hz (by omega) hmax (by omega) hd σ hn hp'.le
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀' hp).mp ?_) hL.le
  exact (Nat.lt_floor_add_one _).le

lemma shade_early (hL : 0 < L) (hm : Earlier o m₀) (hr : ∀ j, Earlier o (r j))
    (hJ : InkOK J)
    {τ b} (hl : C.Light τ) (hb : 2*τ < b)
    (early : ∀ j, ∀ {s}, 0 ≤ s → s ≤ L*b → r j s = m₀ s) :
    ∃ D, Shade C J o r L D := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  refine ⟨b,hr,a,b,m₀,by linarith [hl.nonneg],hab,le_rfl,hm,?_⟩
  intro x T hx hs _
  obtain ⟨i,hi⟩ := C.near x
  obtain ⟨F,hf,late⟩ := hl.flare ha hx hi (ha.trans hs)
  refine ⟨F,fun _ => r i (L*T),hf,fun _ hU _ _ => hJ.const _ hU,?_⟩
  intro z hz y hy ht
  have hp := mul_pos hL hy.span_pos
  rw [shorten,hr i hp (mul_le_mul_of_nonneg_left ht.le hL.le)]
  refine ⟨fun h => early _ hp.le (mul_le_mul_of_nonneg_left h hL.le),?_⟩
  intro _ j hj
  have late : C.Late y i := late _ (by rw [Tilt.norm_sharp]; exact hz.le)
  rw [(late.near_iff j).mp hj]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
