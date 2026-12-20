module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Note
import OAI.NumberTheory.RankCircuits.LT.Amp.Function
import OAI.NumberTheory.RankCircuits.LT.Amp.Stone

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Z : Type}

/-- Local constancy uniform on compacta in one variable. -/
lemma lc_eventually {f : X → Y → Z} (hf : IsLocallyConstant (Function.uncurry f))
    {s : Set Y} (hs : IsCompact s) (x : X) :
    ∀ᶠ w in 𝓝 x, ∀ y ∈ s, f w y = f x y := by
  apply hs.eventually_forall_of_forall_eventually
  intro y _
  filter_upwards [hf.eventually_eq (x,y), (hf.comp_continuous
    (continuous_const (y:=x) |>.prodMk (continuous_snd (X:=X)))).eventually_eq (x,y)]
    with z e h
  exact e.trans h.symm
end

structure Reed (f : t.J v → ℂ) : Prop where
  lc : IsLocallyConstant f
  supp : HasCompactSupport f

lemma reed_zero : t.Reed v (fun _ => 0) := ⟨.zero, .zero⟩

lemma reed_ind {C : Set (t.J v)} (hc : IsCompact C) (ho : IsOpen C) :
    t.Reed v (C.indicator 1) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_,
    .of_support_subset_isCompact hc Set.support_indicator_subset⟩
  by_cases h : x ∈ C
  · filter_upwards [ho.mem_nhds h] with y hy using by simp [hy,h]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with y hy
  rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem h]

lemma ping_lc (d : v.F) : IsLocallyConstant (Function.uncurry (t.ping v d)) := by
  unfold Function.uncurry
  simp only [ping_def]
  exact v.isLocallyConstant_ψ.comp_continuous <|
    (t.continuous_cross v continuous_fst continuous_snd).neg.div_const d

lemma whirl_zero (d : v.F) :
    t.whirl v d (fun _ => 0) = (fun _ => 0) := by
  ext1; simp [whirl_def]

lemma whirl_const_mul (d : v.F) (c : ℂ) (f : t.J v → ℂ) (y : t.J v) :
    t.whirl v d (fun x => c * f x) y = c * t.whirl v d f y := by
  rw [whirl_def,whirl_def, ← integral_const_mul]
  congr 1; ext1; ring

variable {t v} {f g : t.J v → ℂ}

lemma Reed.cont (hf : t.Reed v f) : Continuous f := hf.lc.continuous

lemma Reed.integ (hf : t.Reed v f) : Integrable f (t.breath v) :=
  hf.cont.integrable_of_hasCompactSupport hf.supp

lemma Reed.mul (hf : t.Reed v f) (hg : IsLocallyConstant g) :
    t.Reed v (fun x => g x * f x) :=
  ⟨hg.mul hf.lc,hf.supp.mul_left⟩

lemma Reed.const_mul (hf : t.Reed v f) (c : ℂ) :
    t.Reed v (fun x => c * f x) := hf.mul (.const _)

lemma Reed.scale (hf : t.Reed v f) (u : (t.J v)ˣ) :
    t.Reed v (fun x => f (u.val * x)) :=
  ⟨hf.lc.comp_continuous (continuous_const.mul continuous_id'),
   hf.supp.comp_homeomorph (Homeomorph.smul u)⟩

lemma Reed.ping (hf : t.Reed v f) (d : v.F) (y : t.J v) :
    t.Reed v (fun x => t.ping v d y x * f x) :=
  hf.mul ((t.ping_lc v d).comp_continuous (continuous_const.prodMk continuous_id'))

lemma Reed.add (hf : t.Reed v f) (hg : t.Reed v g) :
    t.Reed v (fun x => f x + g x) :=
  ⟨hf.lc.add hg.lc, hf.supp.add hg.supp⟩

lemma Reed.periods (hf : t.Reed v f) :
    ∀ᶠ z in 𝓝 0, ∀ x, f (x+z) = f x := by
  have h := lc_eventually (f := fun z x => f (x+z))
      (hf.lc.comp_continuous (continuous_snd.add continuous_fst)) hf.supp 0
  simp only [add_zero] at h
  have n : Tendsto (fun z : t.J v => -z) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : t.J v)
  filter_upwards [h, n.eventually h]
    with z hp hn x
  by_cases e : f x = 0
  · by_cases e' : f (x+z) = 0
    · rw [e',e]
    simpa using (hn (x+z) (subset_tsupport _ e')).symm
  exact hp x (subset_tsupport _ e)

lemma whirl_add (hf : t.Reed v f) (hg : t.Reed v g) (d : v.F) (y : t.J v) :
    t.whirl v d (fun x => f x + g x) y = t.whirl v d f y + t.whirl v d g y := by
  simp only [whirl_def,mul_add]
  exact integral_add (hf.ping ..).integ (hg.ping ..).integ


lemma ping_period {d : v.F} {y : t.J v} (hy : t.whirl v d f y ≠ 0)
    (z : t.J v) (hz : ∀ x, f (x+z) = f x) :
    t.ping v d y z = 1 := by
  refine mul_right_cancel₀ hy ?_
  rw [one_mul,whirl_def,← integral_const_mul]
  conv_rhs => rw [← integral_add_right_eq_self _ z]
  congr 1
  ext1 x
  rw [ping_add,hz]
  ring

lemma ping_shift {d : v.F} (hd : d ≠ 0) (y z : t.J v) :
    t.ping v d y (t.ι v (-d) * z) = v.ψ (t.cross v y z) := by
  rw [ping_def,cross_right]
  congr 1
  field_simp

lemma Reed.whirl (hf : t.Reed v f) {d : v.F} (hd : d ≠ 0) :
    t.Reed v (t.whirl v d f) := by
  constructor
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    filter_upwards [lc_eventually (t.ping_lc v d) hf.supp y] with w hw
    rw [whirl_def,whirl_def]
    congr 1
    ext1 x
    by_cases e : f x = 0
    · simp [e]
    rw [hw x (subset_tsupport _ e)]
  have n : Tendsto (fun z => t.ι v (-d) * z) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds (x:= t.ι v (-d)) |>.mul (tendsto_id (α:=t.J v) (x:=𝓝 0))
  obtain ⟨C,hC⟩ := t.bounded_dual v (show {z | ∀ x, f (x+t.ι v (-d)*z) = f x} ∈ 𝓝 0
    from n.eventually hf.periods)
  refine .of_support_subset_isCompact (isCompact_closedBall 0 C) fun y hy => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hC y fun z hz => (ping_shift hd y z).symm.trans (ping_period hy _ hz)


lemma whirl_inj (hf : t.Reed v f) (hg : t.Reed v g) {d : v.F} (hd : d ≠ 0)
    (h : t.whirl v d f = t.whirl v d g) : f = g := by
  let P := fun φ => ∃ y, φ = t.ping v d y
  have cont y : Continuous (t.ping v d y) := t.continuous_ping v d continuous_const continuous_id'
  have z x : t.ping v d x 0 = 1 := by simp [ping_def,cross_zero]
  have nz x y : t.ping v d x y ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ping]; exact one_ne_zero)
  have T : Amp.Tests P := by
    constructor
    · rintro _ ⟨y,rfl⟩; exact cont y
    · exact ⟨0,funext fun x => by rw [ping_comm,z]⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,funext fun x => by rw [ping_comm,ping_comm _ _ _ b,
        ← ping_add,ping_comm]⟩
    · rintro _ ⟨a,rfl⟩
      refine ⟨-a, funext fun x => ?_⟩
      rw [ping_comm,ping_comm _ _ _ (-a)]
      apply mul_left_cancel₀ (nz x a)
      rw [← ping_add,add_neg_cancel,z,Complex.star_def,Complex.mul_conj,
          Complex.normSq_eq_norm_sq,norm_ping]
      simp
  have sep x y (e : ∀ φ, P φ → φ x = φ y) : x = y := by
    refine sub_eq_zero.mp <| t.zero_of_ψ_cross v _ fun z => ?_
    rw [← ping_shift hd,ping_comm]
    apply mul_right_cancel₀ (nz (t.ι v (-d) * z) y)
    rw [← ping_add,sub_add_cancel,one_mul]
    exact e _ ⟨_,rfl⟩
  have F := Amp.density_ofDensity (t.breath v) hf.cont hf.supp
  have G := Amp.density_ofDensity (t.breath v) hg.cont hg.supp
  have e : Amp.ofDensity (t.breath v) f = Amp.ofDensity (t.breath v) g := by
    apply T.ext_amp sep
    rintro _ ⟨y,rfl⟩
    rw [F.eval (cont y),G.eval (cont y)]
    simpa only [whirl_def,mul_comm] using congrFun h y
  rw [e] at F
  exact F.unique G

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
