module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalStar

/-!
# Splitting of the Laplacian

For the symmetric elliptic operator D = d+δ, verify the wave packet
criterion using the explicit symbol and a partition of unity.
Deduce finite-dimensionality of harmonic forms and algebraic splitting,
with Green operator. Includes the homotopy to harmonic projection,
without filtration (the filtered version follows later).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler.KForm

open Set Filter Topology Module Form
open scoped ContDiff ComplexConjugate ComplexOrder

variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X] [T2Space X]
  (τ : KForm X)

-- Throughout this module, assume compact and Hausdorff.


def dirac : End ℂ (Form X) := d + τ.δ

omit [T2Space X] in
lemma dirac_apply (α : Form X) : τ.dirac α = d α + τ.δ α := by rfl

variable {n : ℕ}

omit [T2Space X] in
lemma eval_dirac (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (τ.dirac α).eval e.symm y =
      localDirac (τ.form.eval e.symm) (α.eval e.symm) y := by
  have ht := tests_chart e hy
  have h := Ext.d_congr ((e.open_target.eventually_mem hy).mono fun _ hz => τ.eval_S e hz α)
  rw [dirac_apply, δ_apply, eval_add, eval_d _ ht, eval_neg, eval_S_symm τ e hy,
    eval_d _ ht, h, localDirac, sub_eq_add_neg]

section
variable {K : Set X} {α : Form X}

omit [CompactSpace X] [T2Space X] in
private lemma supported_of_eval (h : α.SupportedIn K) {β : Form X}
    (hz : ∀ {n} (e : Chart X (Cn n)) y, y ∈ e.target →
      α.eval e.symm y = 0 → β.eval e.symm y = 0) :
    β.SupportedIn K := by
  intro x hx
  obtain ⟨e,he⟩ := hasDim_cdim x
  exact (zeroAt_chart e he).mpr (hz e _ (e.map_source he)
    ((zeroAt_chart e he).mp (h x hx)))

omit [T2Space X] in
lemma supported_dirac (h : α.SupportedIn K) (hc : IsClosed K) :
    (τ.dirac α).SupportedIn K := by
  have hs : (τ.S α).SupportedIn K :=
    supported_of_eval h fun e _ hy eq => by rw [τ.eval_S e hy, eq, map_zero]
  rw [dirac_apply, δ_apply]
  exact (h.d hc).add (supported_of_eval (hs.d hc)
    (fun e _ hy eq => by rw [τ.eval_S_symm e hy, eq, map_zero])).neg

lemma metric_eq_integral (P : Patch X) (h : α.SupportedIn P.K) (β : Form X) :
    τ.metric α β =
      ∫ y in P.e '' P.K, density (τ.form.eval P.e.symm y) P.b
        (α.eval P.e.symm y) (β.eval P.e.symm y) ∂(coordMeasure (coords P.b)) := by
  have hs : (reverseForm (bar α)).SupportedIn P.K :=
    supported_of_eval h.bar fun e _ hy eq => by rw [eval_reverseForm e hy, eq, map_zero]
  rw [metric_apply, manifoldIntegral_eq _ P.paired P.compact P.sub (hs.mul_right _)]
  exact MeasureTheory.setIntegral_congr_fun (compact_chart _ P.compact P.sub).measurableSet
    (fun _ hy => τ.eval_density _ (image_chart _ P.sub hy) _ α β)

end

private def chart (P : Patch X) :
    letI := τ.normed
    letI := τ.ips
    EllipticChart (Ext (Cn P.n)) τ.dirac (coords P.b) P.e.target (P.e '' P.K) :=
  letI := τ.normed
  letI := τ.ips
  have sm := smooth_chart P.e τ.form
  have pos : ∀ y ∈ P.e.target, Positive (τ.form.eval P.e.symm y) := fun _ => τ.positive P.e
  { isOpen := P.e.open_target
    compact := compact_chart _ P.compact P.sub
    sub := image_chart _ P.sub
    side := P.side
    eval := fun y =>
      { toFun := fun α => α.eval P.e.symm y
        map_add' := fun _ _ => eval_add ..
        map_smul' := fun _ _ => eval_smul .. }
    smooth := smooth_chart P.e
    S := supported ⊤ P.K
    outside := fun _ h => SupportedIn.chart h P.e
    preserve := fun _ h => τ.supported_dirac h P.compact.isClosed
    localize := fun f hf => exists_supportedIn_chart P.e P.compact.isClosed P.sub f
      ((smoothOn_iff P.e.open_target).mpr hf)
    H := fun y => density (τ.form.eval P.e.symm y) P.b
    smooth_H := density_smooth (sm.comp contDiffOn_fst fun _ h => h.1)
      (fun _ h => pos _ h.1) P.b contDiffOn_snd.fst contDiffOn_snd.snd
    nondeg := fun _ hy _ h => by_contra fun hn => (τ.density_pos P.e hy P.b P.paired hn).ne' h
    pairing := fun _ _ h => τ.metric_eq_integral P h _
    smooth_D := fun s h =>
      (localDirac_smooth P.e.open_target sm pos isOpen_ne
        (fun t => (s t).eval P.e.symm) h).congr (fun _ hy => τ.eval_dirac P.e hy.1 _)
    σ := fun y => diracSymbol (τ.form.eval P.e.symm y)
    homog := fun _ _ => diracSymbol_smul _
    smooth_sym := fun _ => diracSymbol_smooth (sm.comp contDiffOn_fst fun _ h => h.1)
      (fun _ h => pos _ h.1) contDiffOn_snd contDiffOn_const
    phase := fun ξ s β h y hy =>
      (τ.eval_dirac P.e hy β).trans
        ((localDirac_phase P.e.open_target sm pos ξ (smooth_chart P.e s) h y hy).trans
          (congrArg (fun v => wave ξ y • (_ + v)) (τ.eval_dirac P.e hy s).symm))
    elliptic := fun _ hy _ ht _ => (τ.positive P.e hy).elliptic _ _ ht }

lemma dirac_symmetric (α β : Form X) :
    τ.metric (τ.dirac α) β = τ.metric α (τ.dirac β) := by
  simp only [dirac_apply, map_add, LinearMap.add_apply, τ.metric_d, τ.metric_δ]
  exact add_comm _ _

private lemma patch_detection (P : Patch X) :
    letI := τ.normed
    letI := τ.ips
    Detection τ.dirac P.cut := by
  let := τ.normed
  let := τ.ips
  have hd : LinearMap.IsSymmetric τ.dirac := τ.dirac_symmetric
  let f (p : X → ℝ) (y) := (p (P.e.symm y) : ℂ)
  have sm p (hp : ∀ x, SmoothAt p x) : ContDiffOn ℝ ∞ (f p) P.e.target :=
    RegOn.contDiffOn (k := .smooth) (fun _ hy => (hp _).ofReal.comp (P.e.symm.smoothAt hy))
  refine (τ.chart P).detection hd _ _ _ (sm _ P.smooth_p) (sm _ P.smooth_q) ?_
    (P.supported_cut) ?_
  · intro y hy hn
    obtain ⟨h1,h2⟩ := P.outside _ (fun hx => hn ⟨_,hx,P.e.right_inv hy⟩)
    exact ⟨Complex.ofReal_eq_zero.mpr h1, Complex.ofReal_eq_zero.mpr h2⟩
  · intro α y hy
    have h := P.eval_cut α (P.e.symm.smoothAt (image_chart _ P.sub hy))
    dsimp only [f]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, P.pq]
    exact h

lemma dirac_splits :
    FiniteDimensional ℂ (LinearMap.ker τ.dirac) ∧
    IsCompl (LinearMap.ker τ.dirac) (LinearMap.range τ.dirac) := by
  let := τ.normed
  let := τ.ips
  refine Detection.splitting ?_ τ.dirac_symmetric
  obtain ⟨ι,_,P,h⟩ := exists_patches X
  rw [← show (fun α => ∑ i, (P i).cut α) = id from funext (Patch.sum_cut P h)]
  exact Detection.sum _ _ fun i => τ.patch_detection (P i)

/-! ### Laplacian and Green -/

def lap : End ℂ (Form X) := τ.dirac ^ 2

omit [T2Space X] in
lemma lap_dirac (α : Form X) : τ.lap α = τ.dirac (τ.dirac α) := by rw [lap, pow_two, End.mul_apply]

omit [T2Space X] in
lemma lap_apply (α : Form X) : τ.lap α = d (τ.δ α) + τ.δ (d α) := by
  rw [τ.lap_dirac]
  simp only [dirac_apply, map_add, d_d, δ_δ, zero_add, add_zero]
  exact add_comm _ _

omit [T2Space X] in
lemma lap_d (α : Form X) : τ.lap (d α) = d (τ.lap α) := by simp [lap_apply]

omit [T2Space X] in
lemma lap_δ (α : Form X) : τ.lap (τ.δ α) = τ.δ (τ.lap α) := by simp [lap_apply, δ_δ]

omit [T2Space X] in
lemma lap_bar (α : Form X) : τ.lap (bar α) = bar (τ.lap α) := by simp [lap_apply, d_bar, δ_bar]

lemma lap_zero {α : Form X} :
    τ.lap α = 0 ↔ d α = 0 ∧ τ.δ α = 0 := by
  constructor
  · intro h
    have h' : τ.metric (τ.δ α) (τ.δ α) + τ.metric (d α) (d α) = 0 := by
      rw [τ.metric_δ, τ.metric_d, ← map_add, ← τ.lap_apply, h, map_zero]
    rw [add_eq_zero_iff_of_nonneg (τ.metric_nonneg _) (τ.metric_nonneg _)] at h'
    exact ⟨τ.core.definite _ h'.2, τ.core.definite _ h'.1⟩
  · rintro ⟨h,h'⟩
    rw [τ.lap_apply, h, h', map_zero, map_zero, add_zero]

@[expose] def harmonic : Submodule ℂ (Form X) := LinearMap.ker τ.lap

omit [T2Space X] in
lemma mem_harmonic {α} : α ∈ τ.harmonic ↔ τ.lap α = 0 := Iff.rfl

lemma d_harmonic {α} (h : α ∈ τ.harmonic) : d α = 0 := (τ.lap_zero.mp h).1

lemma harmonic_eq : τ.harmonic = LinearMap.ker τ.dirac := by
  ext α
  rw [τ.mem_harmonic, LinearMap.mem_ker]
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := τ.lap_zero.mp h
    rw [dirac_apply, h1,h2, add_zero]
  · intro h; rw [τ.lap_dirac, h, map_zero]

instance : FiniteDimensional ℂ τ.harmonic := by
  rw [τ.harmonic_eq]; exact τ.dirac_splits.1

lemma range_lap : LinearMap.range τ.lap = LinearMap.range τ.dirac := by
  apply le_antisymm
  · rintro _ ⟨α,rfl⟩; exact ⟨_,(τ.lap_dirac α).symm⟩
  · rintro _ ⟨α,rfl⟩
    have h : α ∈ LinearMap.ker τ.dirac ⊔ LinearMap.range τ.dirac :=
      τ.dirac_splits.2.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨x,hx,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add, LinearMap.mem_ker.mp hx, zero_add]
    exact ⟨_,τ.lap_dirac y⟩

lemma lap_splits : IsCompl τ.harmonic (LinearMap.range τ.lap) := by
  rw [τ.harmonic_eq, τ.range_lap]; exact τ.dirac_splits.2

private lemma lap_inj {y z} (hy : y ∈ LinearMap.range τ.lap) (hz : z ∈ LinearMap.range τ.lap)
    (he : τ.lap y = τ.lap z) : y = z :=
  sub_eq_zero.mp (Submodule.disjoint_def.mp τ.lap_splits.disjoint _
    (τ.mem_harmonic.mpr (by rw [map_sub, he, sub_self]))
    ((LinearMap.range τ.lap).sub_mem hy hz))

private lemma lap_inj' {y z} (hy : y ∈ LinearMap.range τ.lap) (hz : z ∈ LinearMap.range τ.lap)
    (he : τ.lap (τ.lap y) = τ.lap (τ.lap z)) : y = z :=
  τ.lap_inj hy hz (τ.lap_inj ⟨_,rfl⟩ ⟨_,rfl⟩ he)

private lemma green_exists :
    ∃ G : End ℂ (Form X), (∀ α, G α ∈ LinearMap.range τ.lap) ∧
      ∀ α, τ.lap (τ.lap (G α)) = τ.lap α := by
  have aux (α : Form X) : ∃ y, τ.lap (τ.lap y) = τ.lap α := by
    have h : α ∈ τ.harmonic ⊔ LinearMap.range τ.lap :=
      τ.lap_splits.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨x,hx,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨y,by rw [map_add, τ.mem_harmonic.mp hx, zero_add]⟩
  have ex (α : Form X) : ∃ y ∈ LinearMap.range τ.lap, τ.lap (τ.lap y) = τ.lap α := by
    obtain ⟨x,hx⟩ := aux α
    obtain ⟨y,hy⟩ := aux x
    exact ⟨τ.lap y, ⟨_,rfl⟩, by rw [hy, hx]⟩
  choose G hG eq using ex
  refine ⟨⟨⟨G,?_⟩,?_⟩, hG, eq⟩
  · exact fun x y => τ.lap_inj' (hG _) (Submodule.add_mem _ (hG _) (hG _))
      (by rw [eq, map_add, map_add, map_add, eq, eq])
  · exact fun c x => τ.lap_inj' (hG _) (Submodule.smul_mem _ _ (hG _))
      (by rw [eq, map_smul, map_smul, map_smul, eq]; rfl)

/-- Green pseudoinverse to lap. -/
def G : End ℂ (Form X) := τ.green_exists.choose

lemma G_mem (α : Form X) : τ.G α ∈ LinearMap.range τ.lap :=
  τ.green_exists.choose_spec.1 α

lemma lap_lap_G (α : Form X) : τ.lap (τ.lap (τ.G α)) = τ.lap α :=
  τ.green_exists.choose_spec.2 α

lemma G_comm (f : Form X → Form X) (hf : ∀ α, τ.lap (f α) = f (τ.lap α)) (α : Form X) :
    τ.G (f α) = f (τ.G α) := by
  refine τ.lap_inj' (τ.G_mem _) ?_ (by rw [τ.lap_lap_G, hf, hf, hf, τ.lap_lap_G])
  obtain ⟨x,hx⟩ := τ.G_mem α
  exact ⟨f x,by rw [hf,hx]⟩

lemma G_d (α : Form X) : τ.G (d α) = d (τ.G α) := τ.G_comm _ τ.lap_d _

/-- Harmonic projection on the total space. -/
def P : End ℂ (Form X) := 1 - τ.lap * τ.G

lemma P_apply (α : Form X) : τ.P α = α - τ.lap (τ.G α) := by rfl

lemma P_mem (α : Form X) : τ.P α ∈ τ.harmonic := by
  rw [τ.mem_harmonic, τ.P_apply, map_sub, τ.lap_lap_G, sub_self]

lemma P_comm {F : Type*} [FunLike F (Form X) (Form X)] [AddMonoidHomClass F (Form X) (Form X)]
    (f : F) (hf : ∀ α, τ.lap (f α) = f (τ.lap α)) (α : Form X) :
    τ.P (f α) = f (τ.P α) := by
  rw [τ.P_apply, τ.P_apply, map_sub, τ.G_comm _ hf, hf]

lemma P_self {α} (h : α ∈ τ.harmonic) : τ.P α = α := by
  rw [τ.P_apply, ← τ.G_comm τ.lap (fun _ => rfl), τ.mem_harmonic.mp h, map_zero, sub_zero]

lemma P_bar (α : Form X) : τ.P (bar α) = bar (τ.P α) := τ.P_comm bar τ.lap_bar _

lemma P_d (α : Form X) : τ.P (d α) = 0 :=
  (τ.P_comm d τ.lap_d _).trans (τ.d_harmonic (τ.P_mem _))

lemma sub_P (α : Form X) :
    α - τ.P α = d (τ.δ (τ.G α)) + τ.δ (τ.G (d α)) := by
  rw [τ.P_apply, sub_sub_cancel, τ.lap_apply, τ.G_d]

lemma sub_P_closed {α : Form X} (h : d α = 0) : α - τ.P α = d (τ.δ (τ.G α)) := by
  rw [τ.sub_P, h, map_zero, map_zero, add_zero]

lemma exact_iff {α : Form X} (h : d α = 0) : τ.P α = 0 ↔ ∃ β, d β = α :=
  ⟨fun he => ⟨_,(τ.sub_P_closed h).symm.trans (by rw [he,sub_zero])⟩,
    by rintro ⟨_,rfl⟩; exact τ.P_d _⟩

end OAI.NumberTheory.Transcendence.Analytic.Kahler.KForm
