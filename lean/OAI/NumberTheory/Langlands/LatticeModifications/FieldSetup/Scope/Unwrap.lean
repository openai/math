module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Shim
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.CalibrationLevel

/-!
# Unwrapping discord into a window

An adelic element near identity at archimedean places, level away from
the donor, and with logDet an integral multiple of logP actually has
archimedean part in the offset group. Uniform chart estimate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Plaque.Cal Digit Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (l : S.Scope p)

private lemma factor [HaveLocale] (h : MGL S.n (Adele F))
    (away : ∀ {q : Nat.Primes}, q.val ≠ p.val →
      primePart q h ∈ S.Kp q) :
    ∃ j : l.J, ∃ r : awayK S.n F p S.b,
      ofArch (arch h) * insertPrime (l.localize j) * r.val = h := by
  obtain ⟨j, hj⟩ := l.localize_homeo.surjective (primePart p h)
  let a := (ofArch (arch h) * insertPrime (l.localize j))⁻¹ * h
  have har : arch a = 1 := by simp [a]
  have hp : primePart p a = 1 := by
    have ah : primePart p (ofArch (arch h)) = 1 := rfl
    simp [a,ah,hj]
  refine ⟨j, ⟨a,(S.guild.mem _).mpr ⟨har, ?_⟩,hp⟩,mul_inv_cancel_left ..⟩
  intro q
  by_cases e : q.val = p.val
  · obtain rfl : q = p := Subtype.ext e
    rw [hp]
    exact Subgroup.one_mem _
  · simpa only [a,map_mul,map_inv,primePart_ofArch,insert_away e,one_mul,inv_one] using
      away e

private lemma control {H : Type} [One H] [TopologicalSpace H] {ι : Type} [Fintype ι]
    [DecidableEq ι] {f : H → Matrix.GeneralLinearGroup ι ℝ} (hf : IsEmbedding f)
    (h1 : f 1 = 1) {P : H → Prop} (hP : ∀ᶠ x in 𝓝 1, P x) :
    ∃ δ > (0 : ℝ), ∀ x, ‖(f x).val - 1‖ ≤ δ → P x := by
  rw [(Units.isOpenEmbedding_val.isEmbedding.comp hf).nhds_eq_comap,
    eventually_comap] at hP
  simp only [Function.comp_apply,h1,Units.val_one] at hP
  obtain ⟨δ,hδ,ok⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hP
  exact ⟨δ,hδ,fun x h => ok (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])) _ rfl⟩

open Matrix in
private lemma entry {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  simpa [mulVec_single,Pi.norm_single] using
    (norm_le_pi_norm _ i).trans (linfty_opNorm_mulVec A (Pi.single j 1))

private lemma cube {g : Offset S.n F} {a : ℝ}
    (ht : ∀ ℓ, ‖S.chart.coord g‖ ≤ ℓ / 2 → g ∈ S.chart.cube ℓ)
    (h : ‖(S.offsetW g).val - 1‖ ≤ a) : g ∈ S.chart.cube (2*a) := by
  apply ht
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  apply le_trans _ h
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [S.coord_apply]
  change ‖((S.offsetW g).val - 1) (S.lie.dst i) (S.lie.src i)‖ ≤ _

  exact entry ..
private lemma inverse_est {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix.GeneralLinearGroup ι ℝ) {ε : ℝ}
    (hε : ε ≤ 1/2) (h : ‖1 - (g⁻¹).val‖ ≤ ε) :
    ‖g.val - 1‖ ≤ 2*ε := by
  let x := g.val - 1
  let y := 1 - (g⁻¹).val
  have id : x = x * y + y := by simp [x,y,sub_mul,mul_sub]
  have : ‖x‖ ≤ ‖x‖ * (1/2) + ε :=
    calc
      ‖x‖ = ‖x * y + y‖ := by rw [← id]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans
        (mul_le_mul_of_nonneg_left (h.trans hε) (norm_nonneg _))) h)
  change ‖x‖ ≤ _
  linarith

variable [HaveLocale] [HaveRep] [HaveOkLie] [HaveBridge]

public lemma unwrap :
    ∃ δ > (0 : ℝ), ∀ (h : MGL S.n (Adele F)) (z : ℤ) (ε : ℝ),
      (logDet h).toAdd = logP p * z →
      (∀ {q : Nat.Primes}, q.val ≠ p.val →
        primePart q h ∈ S.Kp q) →
      ‖1 - (S.infinityW (h⁻¹)).val‖ ≤ ε → ε ≤ δ →
      ∃ w : l.Window, l.shim w = h ∧ w.1 ∈ S.chart.cube (4*ε) := by
  have hp := logP_pos p
  have small : ∀ᶠ x : ArchGL S.n F in 𝓝 1, |(logDet (ofArch x)).toAdd| < logP p := by
    have hc : Continuous (fun x : ArchGL S.n F => |(logDet (ofArch x)).toAdd|) :=
      Continuous.abs (continuous_logDet.comp continuous_ofArch)
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa))
  obtain ⟨r,hr,cr⟩ := control S.rep.real_embedding (by simp; exact map_one S.infinityW) small
  have ok := HaveOkLie.law S
  obtain ⟨t,ht,ct⟩ := control ok.embedding (by simp) ok.chart_ok.toLocal.test
  refine ⟨min (1/2) (min (r/2) (t/2)),by positivity,?_⟩
  rintro h z ε hlog away hne he
  simp only [le_min_iff] at he
  rw [map_inv] at hne
  have ea : S.infinityW h = S.infinityW (ofArch (arch h)) :=
    S.rep.real_congr (arch_ofArch _).symm

  rw [ea] at hne
  have hi := inverse_est _ he.1 hne
  have hlt := cr (arch h) (hi.trans (by linarith [he.2.1]))
  obtain ⟨j,u,hj⟩ := factor l h away
  have eq := congrArg (fun x => (logDet x).toAdd) hj

  rw [map_mul,map_mul logDet,degree_level S.guild.toLevelOK u.property.1,mul_one,toAdd_mul,
    l.bridge.logDet_gauge,hlog] at eq
  rw [← jump] at eq
  have zz : z + l.jump j = 0 := by
    have hw : |(z : ℝ) + l.jump j| < 1 := by
      apply lt_of_mul_lt_mul_left _ hp.le
      rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_one]
      have id : logP p * ((z : ℝ) + l.jump j) = (logDet (ofArch (arch h))).toAdd :=
        by linarith only [eq]
      rwa [id]
    have : |z + l.jump j| < 1 := by exact_mod_cast hw
    rw [abs_lt] at this
    omega
  have zd : (logDet (ofArch (arch h))).toAdd = 0 := by
    rw [show z = - l.jump j by omega,Int.cast_neg] at eq
    linarith
  let g : Offset S.n F := ⟨arch h, show logDet _ = 1 from Multiplicative.toAdd.injective zd⟩
  refine ⟨⟨g,j,u⟩,hj,?_⟩
  rw [show 4 * ε = 2 * (2 * ε) by ring]
  exact cube (ct g (hi.trans (by linarith [he.2.2]))) hi

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
