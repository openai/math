module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Lounge
public import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Circle

/-!
Uniform aperture parameter before choosing a Fan, a Diadem or a Deck.
A beta signet supplies compatible Diadems at logarithmic prime depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

/-- Qualification of a Diadem at this exact geometry. -/
structure Cutglass {g : Rise l Unit} (D : Diadem g) : Prop where
  fits : D.Fits (beta g)
  usable : D.A.Usable

section Signet

open Polynomial

def north (l : S.Scope p) : Signet l Unit where
  t := Tilt.pFlat p
  nonzero := by
    change Tilt.pFlat p ≠ 0
    rw [← norm_ne_zero_iff, Tilt.norm_pFlat]
    have hp : 0 < (p : ℕ) := p.property.pos
    positivity
  small := by
    change ‖Tilt.pFlat p‖ < 1
    rw [Tilt.norm_pFlat]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  q _ _ := X
  vanish _ _ := eval_X
  N _ _ := none

theorem north_fits (g : Rise l Unit) : (north l).Fits (beta g) := by
  intro _ _
  refine ⟨0, ?_⟩
  rw [mul_zero, add_zero]
  rw [show ∀ i j, (north l).q i j = X from fun _ _ => rfl]
  simp only [aeval_X]
  rfl

def polar (g : Rise l Unit) (n : ℕ) : Diadem g := ⟨north l, n⟩

theorem polar_depth (g : Rise l Unit) (n) : (polar g n).A.depth = Digit.logP p := by
  change - Real.log ‖Tilt.pFlat p‖ = _
  rw [Tilt.norm_pFlat, Real.log_inv, neg_neg]

variable {g : Rise l Unit}

theorem cutglass_polar (h : (l.setting Unit).Portrait) (n) : Cutglass (polar g n) :=
  ⟨north_fits g, ⟨fun _ _ => rfl, rfl, h⟩⟩

theorem crown_polar {c : Census} (hc : c.Basic) (ho : g.Ordinary) (m : ℕ) :
    ∃ n ≥ m, ∃ k : Crown (polar g n), c.accept k := by
  let f (s) := c.min (g.shape s)
  refine ⟨max m (Finset.univ.sup f), le_max_left .., ?_⟩
  apply hc.issue
  · exact fun i => Or.inl (ho i)
  · intro s
    exact (Finset.le_sup (f := f) (Finset.mem_univ s)).trans (le_max_right ..)

end Signet

abbrev Belt (g : Rise l Unit) := Daylight.Compact p (g.y ())

namespace Lounge

variable {g : Rise l Unit} (L : Lounge g)

def radius (d : Daylight S) (Y : Set (Root g)) (K : Set S.clock.Color) (a : ℚ) : Prop :=
  (∀ x ∈ Y, (a : ℝ) < d.rate l x K) ∧
  ∀ t ∈ K, ∀ b, ∀ y ∈ Set.Icc 0 (a : ℝ),
    g.Region L.weave.aperture (S.clock.ink b t) y

open Classical in
/-- Standing allowance in the Lounge, independent of Fan and Era. We
intend to spend below this aperture; `radius` keeps extra room. -/
def rate (d : Daylight S) (Y : Set (Root g)) (K : Set S.clock.Color) : ℚ :=
  if h : ∃ a : ℚ, 0 < a ∧ L.radius d Y K (8*a) then h.choose else 1

lemma rate_pos (d : Daylight S) (Y K) : 0 < L.rate d Y K := by
  unfold rate
  split
  · rename_i h
    exact h.choose_spec.1
  · exact one_pos

lemma radius.down {L : Lounge g} {d Y K a b} (r : L.radius d Y K a) (h : b ≤ a) :
    L.radius d Y K b :=
  have h' : (b:ℝ) ≤ a := by exact_mod_cast h
  ⟨fun _ m => h'.trans_lt (r.1 _ m),
    fun _ m _ _ hy => r.2 _ m _ _ ⟨hy.1, hy.2.trans h'⟩⟩

open Filter _root_.Topology in
lemma rate_radius (ho : g.Ordinary) (hap : 0 < L.weave.aperture)
    (d : Daylight S) {Y : Set (Root g)} {K} (hY : Y.Finite) (hK : Belt g K) :
    L.radius d Y K (8 * L.rate d Y K) := by
  unfold rate
  split
  · rename_i h
    exact h.choose_spec.2
  rename_i hn
  exfalso
  apply hn
  have hb (t) (ht : t ∈ K) (b) :
      S.clock.Bold p (g.y ()).order (S.clock.ink b t) := by
    obtain ⟨s,w⟩ := hK.2 _ ht
    refine .ink ?_ w
    cases b
    · exact s
    · rwa [← ho ()]

  obtain ⟨b,hb,r⟩ := Rise.region_ink ho hK.1 hb
  let f : ℚ → ℝ := fun a => ↑(8*a)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt f 0 :=
      (Rat.isEmbedding_coe_real.continuous.comp (continuous_const.mul continuous_id : Continuous (fun a : ℚ => 8*a))).continuousAt
    simpa [f] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have := hY.fintype
  have hr : ∀ᶠ a in (𝓝[>] (0:ℚ)), ∀ x : Y, f a < d.rate l x.1 K :=
    eventually_all.mpr fun x => hf.eventually_lt_const (d.pos l x.1 K)
  apply Filter.Eventually.exists (f := (𝓝[>] (0:ℚ)))
  filter_upwards [self_mem_nhdsWithin, hr, hf.eventually_lt_const (mul_pos hb hap)]
    with a ha hr hr'
  refine ⟨ha, fun _ hx => hr ⟨_,hx⟩, ?_⟩
  exact fun _ m _ _ hy => r _ hap _ m _ _ ⟨hy.1, hy.2.trans hr'.le⟩

end Lounge

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
