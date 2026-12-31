module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.Optics

/-!
# Lit mask issues

A fee with a representative whose coupon reading is an admissible
marker on a season. Uniformly at every sub-mask. We pay the emitted
ticket, not just the vertical fee.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open AG Wall Worth Filter _root_.Topology ClockData.PeakWidth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Mask S} (σ : Summit t Ω)

/-- Joint coupon, see `Eagle.coupon`. -/
abbrev ticket (n : ℕ) (j : ℝ) (f : σ.O.Fee) (a : Mask S) :=
  t.air.reading n (Ω ⊓ a) j (f ∘ σ.site n)

variable [Vent] [Roofs]
  {i : σ.F.I} {n : ℕ} {j : ℝ}

structure Pearl (i : σ.F.I) (n : ℕ) (j : ℝ) (d : (σ.hall i).Fees) (f : σ.O.Fee) :
    Prop where
  late : t.fan.P ≤ n
  radiant : t.air.Radiant (σ.hall i) n j d
  inks : t.air.Inks (σ.hall i) n d (f ∘ σ.site n)

variable {σ} {d : (σ.hall i).Fees} {f : σ.O.Fee}

lemma Pearl.pos (h : σ.Pearl i n j d f) : 0 < j :=
  h.radiant.pos

lemma Pearl.range (h : σ.Pearl i n j d f) (a x) :
    σ.ticket n j f a x ∈ Set.Icc 0 (j * t.air.depth n) :=
  h.radiant.reading_range (k := Ω ⊓ a) h.inks (fun _ hy => hy.1) x

lemma Pearl.dome_gap (h : σ.Pearl i n j d f) {e g}
    (low : σ.Pearl i n j e g) {k : ℝ} (pos : 0 ≤ k)
    (eff : VDivR.Effective (e + k • σ.one i - d)) (a x) :
    σ.ticket n j f a x ≤ σ.ticket n j g a x + k := by
  unfold ticket Airspace.reading
  split
  · next atx =>
    obtain ⟨g,hg,R⟩ := atx.1
    let z : l.Imprint Ω := ⟨fun _ => x.1.label, fun _ => g, hg.1⟩
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    have hz := atx.2
    rw [← h.inks z x rfl R.symm hz, ← low.inks z x rfl R.symm hz]
    have c := h.radiant.toCard
    let := (l.imprint σ.hΩ).action
    have v := c.stationary.nonneg ((l.imprint σ.hΩ).plaques.diagram z) _ hz eff
    rw [map_sub,map_add,map_smul,one_eq,c.survey_flat _ _ hz,smul_eq_mul,mul_one] at v
    exact sub_nonneg.mp v
  exact le_add_of_nonneg_right pos

omit [Roofs] in
lemma Rep.inks (r : σ.Rep i d f) (reads : σ.Reads) (hn : t.fan.P ≤ n) :
    t.air.Inks (σ.hall i) n d (f ∘ σ.site n) := by
  rw [← r]
  intro z x L R hx
  exact (reads hn (x := x) ⟨Airspace.gateway_mark L R z.mem,hx⟩ ⟨L,R⟩ i d).symm

variable [law : VentLaw]
include law

lemma Sound.pearls (h : σ.Sound) (pj : 0 < j) {c : ℝ} (bound : ∀ x, |f x| ≤ c) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j,
      t.fan.P ≤ q.1 ∧ ∀ i d, t.air.Inks (σ.hall i) q.1 d (f ∘ σ.site q.1) →
        σ.Pearl i q.1 q.2 d f := by
  filter_upwards [h.valid.air.light pj (c+1),
    tendsto_fst.eventually (eventually_ge_atTop t.fan.P)] with q light hn
  exact ⟨hn,fun i _ ink => ⟨hn,(h.beacon hn i).radiant ink (fun _ => bound _) light,ink⟩⟩

lemma Sound.pearl_zero (h : σ.Sound) (pj : 0 < j) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j,
      ∀ i, σ.Pearl i q.1 q.2 0 0 := by
  filter_upwards [h.pearls (f := 0) pj (fun _ => (abs_zero (α := ℝ)).le)] with q make i
  exact make.2 _ _ (t.air.inks_zero _ _)

open Pillar

lemma Sound.pearl_one (h : σ.Sound) (pj : 0 < j) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j,
      ∀ i, σ.Pearl i q.1 q.2 (σ.one i) (addC 0 1) := by
  have eq : addC (0 : σ.O.Fee) 1 = 1 := funext fun _ => zero_add 1
  have w := h.pearls (f := 1) pj (fun _ => (abs_one (α := ℝ)).le)
  filter_upwards [w] with q make i
  rw [eq, one_eq]
  exact make.2 _ _ fun _ _ _ _ hx => (h.beacon make.1 i).toCard.survey_flat _ _ hx

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
