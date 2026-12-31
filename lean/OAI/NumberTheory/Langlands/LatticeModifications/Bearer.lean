module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legend
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Studio
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Bearing the cost of the context

For a fixed legend we prove the local absorption criterion, uniform
on a compact set of tints. In ordinary slots no perturbation of
the fee is needed: it's enough that polarization is interior after
forgetting the distinction between the two sides.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter
open scoped Topology

lemma ClockData.Bold.bleed_open {Leg : Type} [Finite Leg] {c : ClockData Leg}
    {p ord x} (h : c.Bold p ord x) :
    ∀ᶠ u in 𝓝 (c.bleed x), ∃ y, c.Bold p ord y ∧ c.bleed y = u := by
  induction h with
  | @ink d t ht hs =>
    rw [bleed_ink]
    filter_upwards [c.image_len_mem_nhds t (ht.eventually.and hs.eventually)] with _ hu
    obtain ⟨s, ⟨a,b⟩, rfl⟩ := hu
    exact ⟨_, .ink a b, c.bleed_ink d s⟩
  | @add x y _ hy ih _ =>
    rw [map_add]
    have t := (continuous_id.sub (continuous_const (y := c.bleed y))).tendsto
      (c.bleed x + c.bleed y)
    simp only [Pi.sub_apply, id_eq, add_sub_cancel_right] at t
    filter_upwards [t.eventually ih]
    rintro u ⟨a,ha,h⟩
    exact ⟨_, ha.add hy, by simp [h]⟩
  | @smul x r _ hr ih =>
    rw [map_smul]
    have t : Tendsto (fun u => r⁻¹ • u) (𝓝 (r • c.bleed x)) (𝓝 (c.bleed x)) :=
      by simpa only [id_eq, inv_smul_smul₀ hr.ne'] using
        (tendsto_const_nhds (x := r⁻¹)).smul (tendsto_id (x := 𝓝 (r • c.bleed x)))
    filter_upwards [t.eventually ih]
    rintro u ⟨a,ha,h⟩
    exact ⟨_, ha.smul hr, by rw [map_smul, h, smul_inv_smul₀ hr.ne']⟩

namespace Legend

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {Z : Finset ℕ} {σ : Type}
  (L : Legend l y Z σ)

/-- Aperture `m` suffices for a payer on width `v` to absorb the horizontal
price of context `u` by a small (`≤ ε`) perturbation.
Exact if all slots are ordinary. -/
def Bears (u v : S.Tints Z) (m ε : ℝ) : Prop :=
  ∃ f, L.O.Valid f ∧ (∀ i, f i ≤ ε) ∧ ((∀ j ∈ Z, (y j).Ordinary) → f = 0) ∧
    L.O.weak (L.mix v) f ∧ L.O.weak (m • L.mix v - L.mix u) (m • f)

variable {L} {u v : S.Tints Z} {m n ε : ℝ}


lemma Bears.mono (b : L.Bears u v m ε) (h : L.Honest) (e : m ≤ n) :
    L.Bears u v n ε := by
  obtain ⟨f, a,g,r, w,z⟩ := b
  refine ⟨f,a,g,r,w,?_⟩
  have t := h.sound.weak_add z (h.sound.weak_smul w (sub_nonneg.mpr e))
  rw [sub_smul, sub_smul] at t
  convert t using 1 <;> abel

lemma Honest.calm_nhds (h : L.Honest) (c : L.Calm)
    (o : ∀ j ∈ Z, (y j).Ordinary)
    (hv : S.Bold p y v) :
    ∀ᶠ t in 𝓝 v, L.O.weak (L.mix t) 0 := by
  have g (j : Z) :=
    (((S.clock.bleed.continuous_of_finiteDimensional.comp (continuous_apply j)).tendsto v).eventually
      (hv j).bleed_open)
  filter_upwards [eventually_all.mpr g] with t ht
  choose u hu e using ht
  have k := c (t-u) (fun j => .inr ⟨o j j.property, by
    simp [e, Function.comp_apply]⟩)
  simpa [← map_add] using h.sound.weak_add k (h.free (h.wide hu))

lemma Honest.bears_nhds (h : L.Honest) (c : L.Calm) (u : S.Tints Z)
    (hv : S.Bold p y v) (he : 0 < ε) :
    ∃ m : ℝ, ∀ᶠ w in 𝓝 (u,v), L.Bears w.1 w.2 m ε := by
  by_cases o : ∀ j ∈ Z, (y j).Ordinary
  · have near := h.calm_nhds c o hv
    rcases mem_nhds_iff.mp near with ⟨s, sub, op, mv⟩
    have a : Tendsto (fun m : ℝ => v - m⁻¹ • u) atTop (𝓝 v) := by
      simpa using (tendsto_const_nhds (x := v)).sub
        ((show Tendsto (fun m : ℝ => m⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).smul
          (tendsto_const_nhds (x := u)))
    obtain ⟨m,hm,mp⟩ := ((a.eventually (op.mem_nhds mv)).and (eventually_gt_atTop 0)).exists
    use m
    have b : Continuous (fun w : S.Tints Z × S.Tints Z => w.2 - m⁻¹ • w.1) :=
      continuous_snd.sub ((continuous_const (y := m⁻¹)).smul continuous_fst)
    filter_upwards [(continuous_snd.tendsto (u,v)).eventually near,
      (b.tendsto (u,v)).eventually (op.mem_nhds hm)] with w aw bw
    refine ⟨0,.zero, fun _ => he.le, fun _ => rfl, aw, ?_⟩
    simpa only [map_sub, map_smul, smul_sub, smul_inv_smul₀ mp.ne'] using
      h.sound.weak_smul (sub bw) mp.le
  obtain ⟨g,f,m,-,-,-,-,sm,val,z⟩ := h.sound.tune h.no_credit
    (h.free.live (h.wide hv)) L.O.costs.zero_mem (L.mix u) ε he
  use m
  have a := ((L.continuous_mix.comp continuous_fst).prodMk
    (L.continuous_mix.comp continuous_snd)).tendsto (u,v)
  filter_upwards [a.eventually z] with w bw
  exact ⟨f,val, fun i => (sm i).trans (zero_add ε).le, fun i => False.elim (o i),
    bw.1, by simpa only [sub_zero, Function.comp_apply] using bw.2⟩

lemma Honest.bears_compact (h : L.Honest) (c : L.Calm)
    {K : Set (S.Tints Z × S.Tints Z)}
    (hk : IsCompact K) (bold : ∀ w ∈ K, S.Bold p y w.2) (he : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ w ∈ K, L.Bears w.1 w.2 m ε := by
  refine hk.induction_on
    (p := fun s => ∀ᶠ m : ℝ in atTop, ∀ w ∈ s, L.Bears w.1 w.2 m ε) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ st h => h.mono fun _ g w hw => g w (st hw)
  · intro s t a b
    filter_upwards [a,b] with m am bm w hw using hw.elim (am w) (bm w)
  · rintro ⟨u,v⟩ e
    obtain ⟨m,t⟩ := h.bears_nhds c u (bold _ e) he
    refine ⟨_,mem_nhdsWithin_of_mem_nhds t,?_⟩
    filter_upwards [eventually_ge_atTop m] with n ge w hw using Bears.mono hw h ge

end Legend
end OAI.NumberTheory.Langlands.LatticeModifications
