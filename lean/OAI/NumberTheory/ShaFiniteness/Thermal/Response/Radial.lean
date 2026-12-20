module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Response.Limit

/-!
## Endpoint response decreases at dyadic scales

Concavity of pairing; inside the bin we subtract pairing against
the lower boundary, but this latter pairing is linear as we can
work in a joint flat there. The scalar exponential transform costs a
small shift in the midpoint inequality, disappearing on taking the
tangent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology

/-- Ultrafilter uniformization from the convergent-parameter criterion. -/
lemma ultra_uniform {B X : Type*} [TopologicalSpace X] {u : Ultrafilter B}
    {s : Set X} (hs : IsCompact s) {P : B → X → Prop}
    (h : ∀ x ∈ s, ∀ f : B → X, (∀ b, f b ∈ s) → Tendsto f u (𝓝 x) →
      ∀ᶠ b in (u : Filter B), P b (f b)) :
    ∀ᶠ b in (u : Filter B), ∀ x ∈ s, P b x := by
  rcases s.eq_empty_or_nonempty with h'|⟨x₀,h₀⟩
  · simp [h']
  have pick (b) : ∃ x ∈ s, P b x → ∀ y ∈ s, P b y := by
    by_cases g : ∀ y ∈ s, P b y
    · exact ⟨_, h₀, fun _ => g⟩
    · push Not at g
      obtain ⟨y,hy,hn⟩ := g
      exact ⟨y,hy, fun h => False.elim (hn h)⟩
  choose f hf e using pick
  obtain ⟨x,hx,ht⟩ := hs.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ b in (u : Filter B), f b ∈ s from .of_forall hf))
  exact (h x hx f hf ht).mono e

private def Mid (a s ε x : ℝ) :=
  1 + exp (a * ((s*2)*x)) ≤ 2 * exp (a * (s*x + s*ε))

private lemma mid_event {B : Type*} {u : Ultrafilter B} {s : B → ℝ}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b)
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (M : ℝ) :
    ∀ᶠ b in (u : Filter B), ∀ x ∈ Set.Icc (-M) M, Mid a (s b) ε x := by
  refine ultra_uniform isCompact_Icc fun v _ f _ hf => ?_
  filter_upwards [Tendsto.eventually_lt
    (pulse_limit a hs (hf.const_mul 2))
    ((pulse_limit a hs (hf.add_const ε)).const_mul 2) (by linarith)] with b hb
  have g := mul_le_mul_of_nonneg_left hb.le (mul_pos ha (hp b)).le
  rw [pulse_eq, mul_left_comm (a * s b), pulse_eq, ← mul_assoc (s b), mul_add (s b)] at g
  unfold Mid
  linarith

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

omit [Fintype ι] in
private lemma mid_pair {x y z : F L} {S} (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (I : Seg L) (hi : indic I.fst ∈ S) (h : cadd x y ≤ dil 2 z) :
    (pair (indic I.snd) x - pair (indic I.fst) x) +
      (pair (indic I.snd) y - pair (indic I.fst) y) ≤
      2 * (pair (indic I.snd) z - pair (indic I.fst) z) := by
  have g := pair_mono_diff (ind_mono (X := F L) I.fst_le_snd) h
  change pair (indic I.snd) _ - pair (indic I.fst) _ ≤
    pair (indic I.snd) _ - pair (indic I.fst) _ at g
  rw [pair_dil_right (by norm_num), pair_dil_right (by norm_num),
    pair_comm, pair_comm _ (cadd x y), hs.flat.linear hx hy hi] at g
  rw [pair_comm _ x, pair_comm _ x, pair_comm _ y, pair_comm _ y]
  linear_combination g + pair_cadd x y (indic I.snd)

omit [Fintype ι] in
private lemma mid_pot {a s ε M : ℝ} (ha : 0 < a) (hp : 0 < s)
    (h : ∀ v ∈ Set.Icc (-M) M, Mid a s ε v)
    {S} (hs : MaxFlat S) {x y : F L} (hx : x ∈ S) (hy : y ∈ S)
    (cx : Capped x) (cy : InCap (-M) M y) (I : Seg L) (hi : indic I.fst ∈ S) :
    I.d (pot a x) + I.d (pot a (cadd x (dil (s*2) y))) ≤
      2 * I.d (pot a (cadd x (dil s (shift y ε)))) := by
  obtain ⟨μ,m⟩ := hs.scores
  have y₁ := hs.flat.dil_mem hy (s*2)
  have y₂ := hs.flat.dil_mem (hs.shift_mem hy ε) s
  have x₁ := hs.flat.cadd_mem hx y₁
  have x₂ := hs.flat.cadd_mem hx y₂
  have c₁ := cx.cadd (cy.capped.dil (s*2))
  have c₂ := cx.cadd ((cy.capped.shift ε).dil s)
  have f := heat_mem a hs hx cx
  have g := heat_mem a hs x₁ c₁
  have k := heat_mem a hs x₂ c₂
  refine mid_pair hs f g I hi (m.le_of_ae hs (hs.flat.cadd_mem f g) (hs.flat.dil_mem k _) ?_)
  filter_upwards [m.ae_cadd f g, m.ae_dil k (by norm_num : (0:ℝ) ≤ 2),
    ae_heat a hs m hx cx, ae_heat a hs m x₁ c₁, ae_heat a hs m x₂ c₂,
    m.ae_cadd hx y₁, m.ae_cadd hx y₂, m.ae_dil hy (show 0 ≤ s*2 by positivity),
    m.ae_dil (hs.shift_mem hy ε) hp.le, m.ae_shift hy ε, m.ae_cap hs hy cy]
    with ω e d u v w b c l r t m
  rw [e,d,u,v,w,b,c,l,r,t, mul_add a, exp_add, mul_add a, exp_add, mul_add s]
  have hm := h _ m
  unfold Mid at hm
  linear_combination (exp (a * ω x) / a) * hm

private lemma Bin.mid_reply (b : Bin D) (n) (i : ι) {s ε : ℝ} (hp : 0 < s)
    (h : ∀ v ∈ Set.Icc (-M p) (M p), Mid (α p (some i)) s ε v)
    {x} (hx : x ∈ b.I) :
    b.reply n (some i) (s*2) (D.probe (some i)) x ≤
      b.reply n (some i) s (shift (D.probe (some i)) ε) x := by
  have hy := D.send_on (b.j n) (D.probe_lives (some i))
  obtain ⟨_,hs,mx,my,mi,-⟩ := D.S.flat_rect (b.disjoint n) (b.supp n (some i)) hy
    (D.S.on_indic.mpr (b.left n)) hy
  have d (s T) : b.reply n (some i) s T x =
      (b.I.left hx).d (b.reply n (some i) s T) := by simp [Seg.d]
  rw [d, d s, d_reply, d_reply, after, after, D.send_shift]
  have e := mid_pot (α_pos p i) hp h hs mx my (b.X.cap _)
    (D.send_bound _ (D.probe_bound _)) (b.I.left hx) mi
  linear_combination (1 / (s*2)) * e

lemma Frame.P_double (r : Frame D) (n) (i : ι) {c : ℝ} (hc : 0 < c) (x) :
    r.P n (some i) (2*c) x ≤ r.P n (some i) c x := by
  have h (ε : ℝ) (he : 0 < ε) :
      r.P n (some i) (2*c) x ≤ r.P n (some i) c x + ε * r.ν (some i) x := by
    rw [P, P, ← r.resp_shift n _ hc (D.probe_cap _)]
    refine le_of_tendsto_of_tendsto (r.lim_resp n _ (by positivity) (D.probe_cap _) x)
      (r.lim_resp n _ hc ((D.probe_cap _).shift _) x) ?_
    filter_upwards [mid_event (r.lim_scale c) (fun b => mul_pos b.pos hc)
      (α_pos p i) he (M p)] with b hb
    rw [mul_comm 2, ← mul_assoc]
    exact b.mid_reply n i (mul_pos b.pos hc) hb (x.mem b)
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
    ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (r.ν (some i) x)
      |>.const_add (r.P n (some i) c x))
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

end OAI.NumberTheory.ShaFiniteness.Thermal
