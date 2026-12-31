module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Germ
public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Pit.Window.Comb

/-!
# Torus joint before a turn
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology Crystal
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {v : I → Venue l y} {k : ℕ} {X : Plinth v k}

variable {β : I → ℝ} {c : ℝ} {i : I} {x : ((v i).quake k).Loupe X.reading}
    {z z' : S.clock.Osc → ℝ} {η : ℝ} {D : X.Regions → ℝ → Prop}

/-- Total slack in a neighboring sample. -/
def slack {α : Type} [Fintype α] (cap lo : ℝ) (hi : α → ℝ) : ℝ :=
  (Fintype.card α + (1:ℝ)) * cap - lo - ∑ j, hi j

structure Joint (X : Plinth v k) (β : I → ℝ) (c : ℝ) {i : I}
    (x : ((v i).quake k).Loupe X.reading) (z : S.clock.Osc → ℝ) (η g : ℝ)
    (b turn : S.clock.Osc → ℝ) (t : ℝ)
    (T : ((v i).quake k).Loupe X.reading) : Prop where
  depth : turn = b + t • (1 : S.clock.Osc → ℝ)
  box : ∀ w, b ≤ w → w ≤ turn → w ∈ X.cone
  pos : 0 < t
  small : t ≤ β i * η
  tick : ∀ j, Tick p ((X.base + turn) j)
  shell : T.shell (X.base + b) ⊆ X.tower β z i
  estimate {f : ((v i).quake k).Pair → ℝ} : Priced X.reading c f →
    ∀ {cap lo : ℝ} {hi : S.clock.Osc → ℝ},
      g * mark X β c f x z ≤ cap →
      lo ≤ mark X β c f x (dip z η) →
      (∀ j, hi j ≤ mark X β c f x (rise z η j)) →
      (pit X c i).value f T (X.base + b) ≤ cap ∧
      (pit X c i).value f T (X.base + turn) ≤
        (pit X c i).value f T (X.base + b) + slack cap lo hi * t / (β i * η)

lemma canRise_near (hz : CanRise X.cone z η) :
    ∀ᶠ w in 𝓝 z, CanRise X.cone w η := by
  have ho := X.goodCone.isOpen
  have hu : ∀ᶠ w in 𝓝 z, ∀ j, rise w η j ∈ X.cone :=
    eventually_all.mpr fun j =>
      (continuous_id.add continuous_const).continuousAt.eventually (ho.mem_nhds (hz.upper j))
  have hl : ∀ᶠ w in 𝓝 z, dip w η ∈ X.cone :=
    (continuous_id.sub continuous_const).continuousAt.eventually (ho.mem_nhds hz.lower)
  have ht : ∀ᶠ w in 𝓝 z, (w + fun _ => η) ∈ X.cone :=
    (continuous_id.add continuous_const).continuousAt.eventually (ho.mem_nhds hz.turn)
  filter_upwards [ho.mem_nhds hz.center,hu,hl,ht] with _ hc hu hl ht using
    ⟨hz.pos,hc,hu,hl,ht⟩

lemma level_dip : level X β i z - (β i * η) • 1 = level X β i (dip z η) := by
  ext
  simp [level,dip]
  ring

lemma level_rise [DecidableEq S.clock.Osc] (j) :
    level X β i z + Pi.single j (β i * η) = level X β i (rise z η j) := by
  ext m
  by_cases e : m = j
  · simp [e,level,rise]; ring
  · simp [e,level,rise]

lemma Day.joint (h : Day X β c i x) (kit : Slope.Kit) (hz : CanRise X.cone z η)
    {g : ℝ} (hg : 1 < g) : ∃ b d t T, Joint X β c x z η g b d t T := by
  classical
  obtain ⟨w,hw,hw₁,hw₂,tick,riseW⟩ := h.dense hz.center hg (canRise_near hz)
  let b := β i • w
  have bm : b ∈ X.cone := X.goodCone.smul_mem h.pos hw
  have hq := mul_pos h.pos hz.pos
  obtain ⟨ε,hε,hcube⟩ := cube (P := fun z => z ∈ X.cone) (X.goodCone.isOpen.mem_nhds bm)
  obtain ⟨t,tickT,ht,ht'⟩ := tick_between p (lt_min hε hq)
  let turn := b + t • (1 : S.clock.Osc → ℝ)
  have box : ∀ y, b ≤ y → y ≤ turn → y ∈ X.cone := fun y hy hy' =>
    hcube y hy (hy'.trans (add_le_add le_rfl (fun j => by
      simpa using (lt_min_iff.mp ht').1.le)))
  obtain ⟨W,rfl,hband,hc⟩ := h.sound.cover x (h.level_mem hw)
  choose a ha using hc.strict_step (fun j => (tick j).scale)
  obtain ⟨T,roots⟩ := hc.full a (fun j => by
    rw [ha, Real.exp_le_one_iff, sub_nonpos]
    exact (hband j).1.le)
  have eq := Slope.Pit.Window.same roots hband (fun j => (ha j).le)
  have ea : level X β i w + t • 1 = X.base + turn := add_assoc ..
  have dm : turn ∈ X.cone := box turn
    (le_add_of_nonneg_right (fun _ => by simpa using ht.le)) le_rfl
  refine ⟨b,turn,t,T,rfl,box,ht,(lt_min_iff.mp ht').2.le,?_,?_,?_⟩
  · intro j
    rw [← ea]
    simpa using (tick j).add tickT
  · rw [h.tower_eq]
    exact eq.subset.trans (W.x.antitone_shell (h.level_mono hw₁))
  intro f hf cap lo hi hcap hlo hhi
  have em : (pit X c i).value f T (X.base + b) = mark X β c f W.x w :=
    congrArg (fun set => sInf (f '' set)) eq
  have hb := (h.cost kit hf hz.center hw hg hw₂).trans hcap
  rw [em]
  refine ⟨hb,?_⟩
  have est := (kit (hf.regular h.sound)).torus W (hf.compare W hc (lo_mem hband))
    hc.full hband roots ha ht hq (ea.symm ▸ h.home dm)
    (by rw [level_dip]; exact h.level_mem riseW.lower)
    (fun j => by rw [level_rise]; exact h.level_mem (riseW.upper j))
  simp only [ea,level_dip,level_rise] at est
  refine est.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub (sub_le_sub
      (mul_le_mul_of_nonneg_left hb (by positivity)) ?_) ?_) ht.le) hq.le))
  · exact hlo.trans (h.mono hf hz.lower riseW.lower (sub_le_sub hw₁ le_rfl))
  · exact Finset.sum_le_sum fun j _ =>
      (hhi j).trans (h.mono hf (hz.upper j) (riseW.upper j) (add_le_add hw₁ le_rfl))

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
