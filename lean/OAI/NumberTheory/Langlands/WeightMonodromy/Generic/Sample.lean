module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Stencil
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Seen
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.WholeVivid
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Sampling and coefficient bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands Langlands

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : ℕ} [Fact p.Prime]

class Inputs : Prop extends DeepAPI where
  rich (F : Type) [Field F] [NumberField F] : Rich F
  height {E : Type} [Field E] [NumberField E] (v : Place E) (x : E) :
    |Real.log (v.abv x)| ≤ Module.finrank ℚ E * weilHeight x

open Real _root_.NumberField

private theorem height_swatch [Inputs] {x : E} {q : Nat.Primes} {C : ℝ} {b : ℕ}
    (hb : Module.finrank ℚ E * C < b)
    (h : ∃ k : ℕ, IsIntegral ℤ ((q.val : E)^k * x))
    (size : weilHeight x ≤ C * log q.val) :
    Swatch q b (b + (b : ℝ)) x := by
  obtain rfl|ne := eq_or_ne x 0
  · exact Swatch.zero ..
  have gt : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  have wall (v : Place E) : |log (v.abv x)| < log ((q.val : ℝ)^b) := by
    apply (Inputs.height v x).trans_lt
    refine (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg _)).trans_lt ?_
    rw [←mul_assoc,log_pow]
    exact mul_lt_mul_of_pos_right hb (log_pos gt)
  have upper (v : Place E) : v.abv x ≤ (q.val : ℝ)^b :=
    ((log_lt_log_iff (v.abv.pos ne) (by positivity)).mp (abs_lt.mp (wall v)).2).le
  constructor
  · obtain ⟨k,hk⟩ := h
    refine integral_iff.mpr fun w => ?_
    rw [map_mul,map_pow]
    by_cases p : w.p = q
    · rw [abv_q w p,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
      exact upper _
    · simpa only [map_mul,map_pow,abv_else w p,one_pow] using integral_iff.mp hk w
  · rw [house,rpow_add (by positivity), rpow_natCast]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun τ => ?_
    change ‖τ _‖ ≤ _
    rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (upper (InfinitePlace.mk τ).toPlace) (by positivity)
  · obtain ⟨w,hw⟩ := FinPlace.p_surjective (K:=E) q
    intro ge
    have lo := (abs_lt.mp (wall w.toPlace)).1
    rw [←log_inv,log_lt_log_iff (by positivity) (w.toPlace.abv.pos ne)] at lo
    exact (lo.not_ge (by simpa using ge w hw)).elim

lemma lift_mul (v : FinPlace F) (x : AbsGal F) : Lift v (x*v.aFrob*x⁻¹) :=
  ⟨_,AbsGal.degree_aFrob _,x,rfl⟩

lemma Lift.form {v : FinPlace F} {g} (h : Lift v g) :
    ∃ z ∈ AbsGal.inertia v.Comp, ∃ x,
      x * (v.loc.galMap z * v.aFrob) * x⁻¹ = g := by
  obtain ⟨τ,e,x,rfl⟩ := h
  refine ⟨τ * (AbsGal.aFrob _)⁻¹,?_,x,?_⟩
  · rw [AbsGal.mem_inertia,map_mul,map_inv,e,AbsGal.degree_aFrob,mul_inv_cancel]
  · simp [FinPlace.aFrob]

variable {H : OpenSubgroup (AbsGal F)}
  {f : AbsGal F → Cp p} {σ : E →+* QpBar p} {t : FinPlace F → E}

theorem depth_auto [Inputs] (hn : H.toSubgroup.Normal) (a : AbsGal F)
    (hu : ∀ᶠ v : FinPlace F in cofinite, ∀ g ∈ AbsGal.inertia v.Comp, v.loc.galMap g ∈ H)
    (h : Vivid H f) {S : Set (FinPlace F)}
    (link : ∀ v, v ∈ S ↔ ∃ g, Lift v g ∧ g*a⁻¹ ∈ H)
    (seen : Seen σ f S t) :
    DepthResult S t (∀ g, g*a⁻¹ ∈ H → f g = 0) := by
  have := hn
  have sets : ∀ᶠ v in degreeOne F, v ∈ S ↔ Hit H a v.aFrob := by
    filter_upwards [hu.degreeOne] with v hv
    rw [link]
    constructor
    · rintro ⟨g,hg,e⟩
      obtain ⟨z,hz,x,rfl⟩ := hg.form
      have w := H.mul_mem (H.inv_mem (hn.conj_mem _ (hv z hz) x)) e
      exact ⟨x,by simpa [mul_assoc] using w⟩
    · rintro ⟨x,e⟩
      exact ⟨_,lift_mul ..,e⟩
  have d j : CommonDepth S t j ↔ CommonDepth {v | Hit H a v.aFrob} t j := by
    refine eventually_congr ((sets.filter_mono powerSavingPlaces_le_degreeOne).mono fun v e => ?_)
    rw [e]
    rfl
  have z : (∀ g, g*a⁻¹ ∈ H → f g = 0) ↔ (∀ g, Hit H a g → f g = 0) := by
    constructor
    · rintro eq g ⟨x,e⟩
      rw [← h.central x]
      exact eq _ e
    · exact fun eq g e => eq g ⟨1,by simpa⟩
  simp only [DepthResult,d,z]
  obtain ⟨⟨u,τ⟩,rfl⟩ := pEmbeddingRes_surjective σ
  obtain ⟨C,hC⟩ := seen
  obtain ⟨b,big⟩ := exists_nat_gt (Module.finrank ℚ E * C)
  refine depth_on hn a hu ((algebraMap _ (Cp p)).comp τ.val)
    ((isometry_algebraMap _ _).comp τ.property) (Inputs.rich _) h
    (b:=b) (C:=b+(b:ℝ)) (by positivity) ?_
  filter_upwards [sets,hC,h.unram.degreeOne] with v eq hc uh hit
  obtain ⟨⟨g,hg,val⟩,inte,sz⟩ := hc (eq.mpr hit)
  refine ⟨val.trans ?_,height_swatch big inte sz⟩
  obtain ⟨y,hy,x,rfl⟩ := hg.form
  rw [h.central,uh y hy]

theorem depth_whole [Inputs] {ι : Type} [Fintype ι] [Nonempty ι]
    {X : ι → FRep (QpBar p) (AbsGal F)} {w : ι → Cp p}
    (h : Whole X w) (seen : Seen σ (mix X w) Set.univ t) :
    ∃ j : ℤ, CommonDepth Set.univ t j ∧
      (∀ i, CommonDepth Set.univ t i → i = (j : WithTop ℤ)) := by
  obtain ⟨j,dep,uniq,z⟩ := depth_auto (H:=⊤)
    (show (⊤ : Subgroup (AbsGal F)).Normal from inferInstance) 1
    (Eventually.of_forall fun _ _ _ => trivial) h.vivid
    (fun v => iff_of_true (Set.mem_univ v) ⟨_,lift_mul v 1,trivial⟩) seen
  have n : j ≠ ⊤ := fun e => h.ne (funext fun g => z.mp e g trivial)
  obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp n
  exact ⟨j,dep,uniq⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
