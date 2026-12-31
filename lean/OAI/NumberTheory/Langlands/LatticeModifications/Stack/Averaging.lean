module

public import OAI.NumberTheory.Langlands.LatticeModifications.Integrity

/-!
# Averaging scalar recovery

Obtain recovery with the actual pressure supremum; check its well-definedness,
allowing even upper expectation for nonmeasurable choices. The recovery bound
itself gives the uniform pressure control we need.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter Topology PressureStat

variable {I E A : Type*} {U : UFrame I}

private lemma lower_mean (m : Statistic E) {f} {a : ℝ} (hf : Boxed f)
    (h : ∀ e, a ≤ f e) : a ≤ m.mean f := by
  have h' := m.sub_le (f := fun _ => 0) ⟨0,0,fun _ => ⟨le_rfl,le_rfl⟩⟩ hf
    (fun e => sub_le_sub_left (h e) 0)
  rw [m.zero] at h'
  linarith

private lemma upper_mean (m : Statistic E) {f} {a : ℝ} (hf : Boxed f)
    (h : ∀ e, f e ≤ a) : m.mean f ≤ a := by
  have h' := m.sub_le (g := fun _ => 0) hf ⟨0,0,fun _ => ⟨le_rfl,le_rfl⟩⟩
    (fun e => sub_le_sub (h e) le_rfl)
  simpa only [m.zero, sub_zero] using h'

private lemma regular {L : A → I → E → ℝ} {d : ℝ} [Nonempty A]
    (hL : ∀ a, ∀ᶠ i in U.f, ∀ e, L a i e ∈ Set.Icc 0 d)
    (m : I → Statistic E) :
    Regular U L m := by
  have box a : ∀ᶠ i in U.f, Boxed (L a i) :=
    (hL a).mono fun _ h => ⟨0,d,h⟩
  let x a i := (m i).mean (L a i)
  have lim (a) : limUnder U.f (x a) ≤ d ∧ Tendsto (x a) U.f (𝓝 (limUnder U.f (x a))) := by
    have e : ∀ᶠ i in U.f, x a i ∈ Set.Icc 0 d := by
      filter_upwards [hL a, box a] with i hi b
      exact ⟨lower_mean _ b (fun _ => (hi _).1), upper_mean _ b (fun _ => (hi _).2)⟩
    obtain ⟨r, hr, t⟩ := (isCompact_Icc (a := 0) (b := d)).ultrafilter_le_nhds'
      (U.ultra.map (x a)) e
    change Tendsto (x a) U.f (𝓝 r) at t
    rw [t.limUnder_eq]
    exact ⟨hr.2,t⟩
  refine ⟨box, fun a => ⟨_,?_, (lim a).2⟩, ?_⟩
  · exact le_ciSup ⟨d, Set.forall_mem_range.mpr (fun a => (lim a).1)⟩ a
  intro c hc
  obtain ⟨a,ha⟩ := exists_lt_of_lt_ciSup hc
  exact ⟨a,_,ha,(lim a).2⟩

structure Guarantee (U : UFrame I)
    (L : A → I → E → ℝ) (z : I → ℝ → E → ℝ)
    (b : ℝ) (floor : ℝ → ℝ) : Prop where
  boxed : ∀ᶠ i in U.f, ∀ w > b, Boxed (z i w)
  pressure (m : I → Statistic E) : Regular U L m
  recovery (m : I → Statistic E) :
    ∀ᶠ i in U.f, ∀ w > b,
      (1 - b/w) * max (floor (PressureStat.pressure U L m)) 0 ≤ (m i).mean (z i w)

private lemma affine_mean (m : Statistic E)
    {a d t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) {f g}
    (hf : Boxed f) (hg : Boxed g) (h : ∀ e, t * (a*f e + d) ≤ g e) :
    t * (a*m.mean f + d) ≤ m.mean g := by
  have h' : ∀ e, (t*a)*f e - g e ≤ -(t*d) := by intro e; linarith [h e]
  have h'' := m.sub_le (hf.mul (mul_nonneg ht ha)) hg h'
  rw [m.scale hf (mul_nonneg ht ha)] at h''
  linarith

theorem guarantee [Nonempty A] [Nonempty E]
    {L : A → I → E → ℝ} {z : I → ℝ → E → ℝ}
    {b d a d₀ d₁ : ℝ} (hb : 0 < b) (ha : 0 < a) (room : d₀ < d₁)
    (bound : ∀ᶠ i in U.f, ∀ w > b, ∀ e, z i w e ∈ Set.Icc 0 d)
    (pos : ∀ x i e, 0 ≤ L x i e)
    (earn : ∀ x (e : I → E), ∀ᶠ i in U.f, ∀ w > b,
      (1 - b/w) * (a*L x i (e i) + d₁) ≤ z i w (e i)) :
    Guarantee U L z b (fun p => a*p + d₀) := by
  have uniform (x) : ∀ᶠ i in U.f, ∀ e w, b < w →
      (1 - b/w) * (a*L x i e + d₁) ≤ z i w e :=
    U.eventually_forall.mpr (earn x)
  have bounded (x) : ∀ᶠ i in U.f, ∀ e, L x i e ∈ Set.Icc 0 ((2*d - d₁)/a) := by
    filter_upwards [uniform x,bound] with i h bnd e
    have h2 : b < 2*b := by linarith
    have h' := (h e _ h2).trans (bnd _ h2 _).2
    rw [show b / (2*b) = 1/2 by field_simp] at h'
    exact ⟨pos ..,(le_div_iff₀ ha).mpr (by linarith only [h'])⟩
  have boxed : ∀ᶠ i in U.f, ∀ w > b, Boxed (z i w) :=
    bound.mono fun _ h _ hw => ⟨_,_,h _ hw⟩
  have reg := regular bounded
  refine ⟨boxed, reg, fun m => ?_⟩
  let p := pressure U L m
  obtain ⟨x,r,hr,t⟩ := (reg m).sharp _ (sub_lt_self p (div_pos (sub_pos.mpr room) ha))
  filter_upwards [t.eventually (lt_mem_nhds hr), (reg m).boxed x, boxed, uniform x, bound]
    with i hi hf hz earn' bnd w hw
  have ht : 0 ≤ 1 - b/w := sub_nonneg.mpr (div_le_one (hb.trans hw) |>.mpr hw.le)
  rw [mul_max_of_nonneg _ _ ht, mul_zero]
  refine max_le ?_ (lower_mean _ (hz _ hw) (fun _ => (bnd _ hw _).1))
  apply le_trans _ (affine_mean _ ha.le ht hf (hz _ hw) fun e => earn' e w hw)
  apply mul_le_mul_of_nonneg_left _ ht
  have hr' : (p - (m i).mean (L x i)) * a ≤ d₁ - d₀ :=
    (le_div_iff₀ ha).mp (sub_le_comm.mp hi.le)
  unfold p at hr'
  linarith only [hr']

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
