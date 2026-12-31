module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Piece
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Aim
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Parameters for a sequence of seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open Filter ArithmeticIntersections FundamentalCurve TimeGroup
open scoped Ac Topology

variable {B : Base} {T : Tower B}

def Spark.Slab {c : Backdrop T} {e : ℝ} (s : c.Spark e) : Prop :=
  ∃ a, s.g = Profile.slab a (a+1) (e-s.m)

structure Ignites (c : Backdrop T) (A : T.Atlas) (e : ℝ) (s : ℕ → c.Spark e) : Prop where
  slab : ∀ n, (s n).Slab
  aim : A.label.source.Aims atTop (fun _ ↦ e) 1 (fun n ↦ (s n).f)
  ratio : Tendsto (fun n ↦ (s n).f.mass / (s n).m) atTop (𝓝 1)
  charge : Tendsto (fun n ↦ (s n).charge) atTop (𝓝 0)

theorem Ignites.small [SecondCountableTopology T.K] {c : Backdrop T} {A : T.Atlas}
    {e : ℝ} {s : ℕ → c.Spark e} (h : c.Ignites A e s) :
    Tendsto (fun n ↦ (s n).m) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.aim.mass
    (fun n ↦ (s n).pos.le) (fun n ↦ (s n).lt_mass.le)

section

variable (c : Backdrop T) [c.Valid] (A : T.Atlas) [A.Valid] [A.Unit]


/-- A slot-price trick: energy + moment is exactly height one past the mass. -/
private theorem seat_height_succ {F : Profile c.sky.G} (hf : c.sky.Regular F)
    {w : ℝ} (hw : w - F.mass = 1) :
    -(A.tape.T w).d ((c.seat A).l.kernel w F) =
      ↑((c.sky.energy F).toReal + F.moment : ℝ) := by
  have h : F.mass < w := by linarith only [hw]
  refine (c.seat_height A F h).trans ?_
  rw [hw, one_mul, EReal.coe_add, EReal.coe_ennreal_toReal hf.2]

variable [B.Valid] [B.R.Ambient] [T.Valid] [SecondCountableTopology T.K]
    [LevelSourceAPI] [KernelAPI]

include A

private theorem charge_scale (F : Profile c.sky.G) (z : TimeGroup c.sky.G)
    (hf : c.sky.Regular F) (hf' : c.sky.Regular (F.right z)) :
    (c.sky.energy (F.right z)).toReal + (F.right z).moment =
    scale z * ((c.sky.energy F).toReal + F.moment) := by
  let w := F.mass + 1
  have hw : 0 ≤ w := add_nonneg F.mass_nonneg zero_le_one
  have hw' : w - F.mass = 1 := add_sub_cancel_left _ _
  apply EReal.coe_injective
  rw [EReal.coe_mul,
      ← seat_height_succ c A hf' ((F.mass_right z) ▸ hw'),
      ← seat_height_succ c A hf hw', mul_neg]
  congr 1
  have h := (A.isTape.lie c.q).source_good.sectionLaws
  have he := h.d_act (h.core_ker hw F) z
  rw [h.act_ker hw] at he
  exact he

private theorem cheap_slab (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, |(c.sky.energy (.slab a (a+1) x)).toReal +
      (Profile.slab (G := c.sky.G) a (a+1) x).moment| ≤ ε := by
  let F : Profile c.sky.G := Profile.slab 0 1 x
  obtain ⟨a,ha⟩ : ∃ a : ℝ, |Real.exp a * ((c.sky.energy F).toReal + F.moment)| ≤ ε := by
    refine Filter.Eventually.exists (f := atBot) ?_
    have h := Real.tendsto_exp_atBot.mul_const ((c.sky.energy F).toReal + F.moment)
    rw [zero_mul] at h
    exact (h.eventually (Metric.ball_mem_nhds _ hε)).mono fun _ h' ↦ by
      simpa using (Metric.mem_ball.mp h').le
  let z : TimeGroup c.sky.G := (.ofAdd a, 1)
  have he : F.right z = .slab a (a+1) x := by
    ext y
    have hr : y * z⁻¹ ∈ rect 0 1 Set.univ ↔ y ∈ rect a (a+1) Set.univ := by
      simp only [mem_rect, Set.mem_Ioc, Set.mem_univ, and_true]
      change (0 < y.1.toAdd + -a ∧ y.1.toAdd + -a ≤ 1) ↔ _
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [Profile.right_apply]
    simp [F, Profile.slab, Profile.coe_bar, Set.indicator, hr]
  use a
  rw [← he, charge_scale c A F z (c.slabLaw.regular _ _ _)
      (he.symm ▸ c.slabLaw.regular _ _ _)]
  exact ha

private theorem exists_spark {e : ℝ} (he : 0 < e) {U : Set T.Z} (hU : U ∈ 𝓝 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : c.Spark e, s.Slab ∧ A.label.source.Focus e U δ s.f ∧
      s.f.mass / s.m = 1 + δ ∧ |s.charge| ≤ δ := by
  have : (A.label.source.focusing e 1).NeBot :=
    KernelSource.CanFocus.neBot A.isTape.source_good.canFocus he 1
  have hm := A.label.source.aims_focusing e 1
  have h1 : 1 < 1 + δ := lt_add_of_pos_right _ hδ
  have h0 : 0 < 1 + δ := zero_lt_one.trans h1
  obtain ⟨f,hf,hsmall,hν⟩ : ∃ f, A.label.source.Focus e U δ f ∧ f.mass < e ∧
      1 / (1 + δ) < f.moment / f.mass := by
    have h := hm.moment_div_mass
    rw [scale_one] at h
    exact ((hm U hU δ hδ).and ((hm.mass.eventually (gt_mem_nhds he)).and
      (h.eventually (lt_mem_nhds ((div_lt_one h0).mpr h1))))).exists
  let m := f.mass / (1 + δ)
  have hp : 0 < m := div_pos hf.mass_pos h0
  have hμ : m < f.mass := div_lt_self hf.mass_pos h1
  have hν' : m < f.moment := by
    simpa only [one_div, ← div_eq_inv_mul] using (lt_div_iff₀ hf.mass_pos).mp hν
  obtain ⟨a,ha⟩ := cheap_slab c A (e-m) (mul_pos hδ hp)
  have hg : (Profile.slab (G := c.sky.G) a (a+1) (e-m)).mass = e-m := by
    rw [Profile.mass_slab, add_sub_cancel_left, max_eq_left zero_le_one,
      max_eq_left (sub_nonneg.mpr (hμ.trans hsmall).le), one_mul]
  let s : c.Spark e := ⟨f, _, m, hp, c.slabLaw.regular _ _ _, hf.lsc, hg, hμ, hν'⟩
  refine ⟨s, ⟨a, rfl⟩, hf, ?_, ?_⟩
  · exact (div_eq_iff hp.ne').mpr (mul_div_cancel₀ _ h0.ne').symm
  · rw [Spark.charge, abs_div, abs_of_pos s.pos]
    exact (div_le_iff₀ s.pos).mpr ha

theorem exists_ignites {e : ℝ} (he : 0 < e) : ∃ s, c.Ignites A e s := by
  obtain ⟨U,hU⟩ := Filter.exists_antitone_basis (𝓝 (1 : T.Z))
  obtain ⟨δ,-,hp,hδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose s hs hf hμ hc using fun n ↦ exists_spark c A he (hU.mem n) (hp n)
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · intro V hV ε hε
    obtain ⟨m,hm⟩ := hU.mem_iff.mp hV
    filter_upwards [eventually_ge_atTop m, hδ.eventually (ge_mem_nhds hε)]
      with n hn hn' using (hf n).mono ((hU.antitone hn).trans hm) hn'
  · simpa [hμ] using hδ.const_add 1
  · exact squeeze_zero_norm' (.of_forall hc) hδ

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
