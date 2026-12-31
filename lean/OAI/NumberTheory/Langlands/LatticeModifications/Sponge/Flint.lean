module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Rainbow

/-! Selecting rays out of rainbow evidence -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply ArithmeticShtukas Cuisine Tide Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

structure GlowPair (t : Terrain l (fun _ => a)) (g : Choreo.Tune l a) (H J : Qty)
    (u : S.clock.Pigment → ℝ) : Prop where
  left : g.pair.fx.White H
  right : g.pair.fy.White J
  here : t.sched.paint g.pair.fx (fun i => (H i : ℝ)) = u
  there : t.sched.paint g.pair.fy (fun i => (J i : ℝ)) = u
  bold : S.clock.Bold p a.order u

variable {t : Terrain l (fun _ => a)} {g : Choreo.Tune l a}

lemma Rainbow.glow (h : Rainbow t g)
    {f : Face} (fit : t.Fits f) (sub : g.pair.face ⊆ f) :
    ∃ H J u, GlowPair t g H J u ∧
      (∀ i ∈ g.pair.fx, 0 < H i) ∧ 0 < J g.right := by
  obtain ⟨H,J,x,y,hH,hJ,e⟩ := h
  refine ⟨H,J,_,⟨x,y,rfl,e.symm,?_⟩,hH,hJ⟩
  apply S.clock.bold_tint
  · refine ⟨fun i => ?_, fun h => ?_⟩
    · change 0 ≤ (H i : ℝ)
      exact_mod_cast (hH i i.property).le
    · apply (not_le.mpr (hH _ g.left.property))
      exact_mod_cast (show (H g.left : ℝ) ≤ 0 from h g.left)
  intro i _
  exact fit.legal.chamber i.1 (sub (Finset.mem_union_left _ i.property))

lemma soonBay {f : Face} {s : Bay f} {H : Qty} (x : f.White H)
    (h : 0 < H s.hub) : ∀ᶠ v : ℚ in atTop, s.Wide (v • H) := by
  obtain ⟨b,hb⟩ := exists_rat_gt s.bound
  filter_upwards [(tendsto_id.atTop_mul_const h).eventually (eventually_ge_atTop b),
    eventually_gt_atTop 0] with v hv p
  refine ⟨⟨?_,fun i => mul_nonneg p.le (x.nonneg i), ?_⟩, hb.trans_le (Rat.cast_le.mpr hv)⟩
  · intro i hi
    change v * H i = _
    rw [x.supports i hi, mul_zero]
  intro i hi
  obtain ⟨k,hk⟩ := x.positive i hi
  exact ⟨k,mul_pos p hk⟩

variable {I : Type} {M : Machine I} {P : Lamps M} [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {s : PIT.Station I} {r : Recipe s.U P Z} {area : Z → ℝ} {κ : ℝ}

theorem bonfire_of_rainbow
    {f : Face} {σ : Strait g.pair}
    (fit : t.Fits f) (sub : g.pair.face ⊆ f)
    (sound : σ.Sound) (hub : σ.right.hub = g.right.val) (h : Rainbow t g)
    (b : ∀ H J u, GlowPair t g H J u →
      ∃ L : ℝ, ∀ v w : ℚ, 0 < v → 0 < w → L ≤ w →
        σ.left.Wide (v • H) → σ.right.Wide (w • J) →
        Banked s r area κ {g.pair.x} {g.pair.y} (v • H) (w • J)) :
    Bonfire s r σ area κ := by
  obtain ⟨H,J,u,pair,hH,hJ⟩ := h.glow fit sub
  obtain ⟨L,b⟩ := b H J u pair
  obtain ⟨a,ha⟩ := exists_rat_gt L
  have y := soonBay (s := σ.right) pair.right (by rw [hub]; exact hJ)
  obtain ⟨w,right,wp,wb⟩ := (y.and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop a))).exists
  have x := soonBay (s := σ.left) pair.left (hH _ sound.left)
  obtain ⟨c,left,cp⟩ := (x.and (eventually_gt_atTop 0)).exists
  refine ⟨_,_,left,right,fun i hi => mul_pos cp (hH _ hi),?_⟩
  filter_upwards [(tendsto_id.atTop_mul_const cp).eventually x, eventually_gt_atTop 0]
    with t xt tp
  rw [← mul_smul]
  exact b _ _ (mul_pos tp cp) wp (ha.le.trans (Rat.cast_le.mpr wb)) xt right

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
