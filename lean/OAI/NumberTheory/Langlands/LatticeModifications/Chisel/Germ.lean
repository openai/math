module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Chord

/-!
# Density of strict depths and the no-holes theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel

open ArithmeticGeometry.Langlands
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology Crystal
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {v : I → Venue l y} {k : ℕ} {X : Plinth v k}

variable {β : I → ℝ} {c : ℝ} {i : I} {x : ((v i).quake k).Loupe X.reading}
    {z z' : S.clock.Osc → ℝ} {η : ℝ} {D : X.Regions → ℝ → Prop}

def Tick (p : Nat.Primes) (a : ℝ) : Prop := ∃ s : ℚ, a = Real.log p * s

lemma Tick.add {a b : ℝ} (ha : Tick p a) (hb : Tick p b) : Tick p (a+b) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a+b,by rw [Rat.cast_add,mul_add]⟩

lemma Tick.scale {a} (ha : Tick p a) : ∃ x : Grain p, ‖x‖ = Real.exp (-a) := by
  obtain ⟨a,rfl⟩ := ha
  refine ⟨Tilt.scale p a, ?_⟩
  rw [Tilt.norm_scale, ← Real.exp_log (pRad_pos ..), log_pRad]
  congr 1
  ring

lemma tick_between (p : Nat.Primes) {a b : ℝ} (h : a < b) :
    ∃ t, Tick p t ∧ a < t ∧ t < b := by
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  obtain ⟨s,ha,hb⟩ := exists_rat_btwn (div_lt_div_of_pos_right h hp)
  exact ⟨_,⟨s,rfl⟩,(div_lt_iff₀' hp).mp ha,(lt_div_iff₀' hp).mp hb⟩

lemma tick_map (p : Nat.Primes) {a b m : ℝ} (hm : 0 < m) (c : ℝ) (h : a < b) :
    ∃ t, Tick p (c + m*t) ∧ a ≤ t ∧ t ≤ b := by
  obtain ⟨v,hv,ha,hb⟩ := tick_between p (add_lt_add_right (mul_lt_mul_of_pos_left h hm) c)
  refine ⟨(v-c)/m,by rwa [mul_div_cancel₀ _ hm.ne',add_sub_cancel],?_,?_⟩
  · rw [le_div_iff₀' hm]; linarith
  · rw [div_le_iff₀' hm]; linarith

lemma cube {α : Type} [Fintype α] {P : (α → ℝ) → Prop} {z} (h : ∀ᶠ x in 𝓝 z, P x) :
    ∃ ε > (0:ℝ), ∀ x ≥ z, x ≤ z + ε • (1 : α → ℝ) → P x := by
  obtain ⟨ε,hε,hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨ε,hε,fun x hx hx' => hs (Metric.mem_closedBall.mpr ((dist_pi_le_iff hε.le).mpr ?_))⟩
  intro i
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx i)), sub_le_iff_le_add']
  simpa using hx' i

namespace Day
variable (h : Day X β c i x)
include h

lemma level_mono : Monotone (level X β i) :=
  fun _ _ he => add_le_add le_rfl (smul_le_smul_of_nonneg_left he h.pos.le)

lemma dense (hz : z ∈ X.cone) {d : ℝ} (hd : 1 < d) {P : (S.clock.Osc → ℝ) → Prop} (hp : ∀ᶠ x in 𝓝 z, P x) :
    ∃ w ∈ X.cone, z ≤ w ∧ w ≤ d • z ∧ (∀ j, Tick p (level X β i w j)) ∧ P w := by
  have hc : ∀ᶠ w in 𝓝 z, w ∈ X.cone := X.goodCone.isOpen.mem_nhds hz
  obtain ⟨ε,hε,hP⟩ := cube (hp.and hc)
  choose w ht hw hw' using fun j => tick_map p h.pos (X.base j)
    (lt_min (lt_mul_of_one_lt_left (X.goodCone.pos hz j) hd)
      (lt_add_of_pos_right (z j) hε))
  obtain ⟨h₁,h₂⟩ := hP w hw (fun j => by simpa using (hw' j).trans (min_le_right ..))
  exact ⟨w,h₂,hw,fun j => (hw' j).trans (min_le_left ..),ht,h₁⟩

variable {f : ((v i).quake k).Pair → ℝ} (kit : Slope.Kit) (hf : Priced X.reading c f)

include kit hf

lemma germ_bound (hz : z ∈ X.cone) {ρ : I → ℝ} (hρ : 0 < ρ i) {b}
    (hb : ∀ y ∈ X.germs β z ρ i, b ≤ f y) :
    b ≤ mark X β c f x z := by
  suffices H : ∀ d : ℝ, 1 < d → b ≤ d * mark X β c f x z by
    rw [← one_mul (mark ..)]
    exact ge_of_tendsto (f := fun d => d * mark X β c f x z) (x := 𝓝[>] 1)
      (continuous_id.mul continuous_const).continuousWithinAt
      ((eventually_mem_nhdsWithin).mono fun _ hd => H _ hd)
  intro d hd
  have hp : ∀ᶠ w in 𝓝 z, level X β i w ≤ (level X β i z + fun _ => ρ i) := by
    refine eventually_all.mpr (fun j => ?_)
    have hc : Continuous (fun w => level X β i w j) :=
      continuous_const.add (continuous_const.mul (continuous_apply _))
    exact hc.continuousAt.eventually (ge_mem_nhds (lt_add_of_pos_right _ hρ))
  obtain ⟨w,hw,hw₁,hw₂,ht,hp⟩ := h.dense hz hd hp
  apply le_trans _ (h.cost kit hf hz hw hd hw₂)
  by_contra! hl
  obtain ⟨W,rfl,hw',hc⟩ := h.sound.cover x (h.level_mem hw)
  obtain ⟨y,hy,hy',hl'⟩ := (kit (hf.regular h.sound)).shell W hc.full hw'
    (hc.strict_step fun j => (ht j).scale) hl
  exact hl'.not_ge (hb y ⟨_,h.root,_,⟨h.level_mono hw₁,hp⟩,ht,hc.exactDepth hw' hy hy'⟩)

end Day

theorem Driver.holes (hd : Driver U X β c) (kit : Slope.Kit) (adv : Advised U X β c D) :
    X.NoHoles U β D := by
  intro z hz ρ hρ a ha
  obtain ⟨f,o⟩ := adv a
  apply (o.truth (permit_tower hz) le_rfl).mpr
  intro b hb
  filter_upwards [o.priced, mist_snd.eventually hd, mist_snd.eventually hρ,
    (o.truth (permit_germs hz ρ) le_rfl).mp ha b hb] with t hf hd hρ hm
  obtain ⟨x,h⟩ := hd
  exact (h.floor hf hz).mpr (h.germ_bound kit hf hz hρ hm)

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
