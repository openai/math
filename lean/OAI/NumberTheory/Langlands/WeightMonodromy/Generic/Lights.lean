module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Kernel
public import OAI.NumberTheory.Langlands.LFieldEnvelope
public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.LocalFieldBase
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.CompletelySplitBasic
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.LFieldFrobenius
import OAI.NumberTheory.Langlands.LFieldVisible
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram

/-!
# Lighthouse tower

Keep track of both row congruences and a cyclotomic multiplier to the
required precision.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands

open _root_.Filter FinPlace

variable {F : Type} [Field F] [NumberField F]
  (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local instance : Fact (resChar K).val.Prime := ⟨(resChar K).2⟩

def light (k : ℕ) : AbsGal F →ₜ* K where
  toFun g := padicHom K (norm_resChar K) (cycloQ F _ g) ^ k
  map_one' := by simp
  map_mul' _ _ := by simp [mul_pow]
  continuous_toFun :=
    ((isometry_padicHom K (norm_resChar K)).continuous.comp (cycloQ F _).continuous).pow k

variable (k : ℕ)

omit [NumberField F] in
theorem light_apply (g : AbsGal F) :
    light K k g = padicHom K (norm_resChar K) (cycloQ F _ g) ^ k := rfl

theorem light_frob (v : FinPlace F) (h : v.p ≠ resChar K) :
    light K k v.aFrob = (v.q : K)^k := by
  simp [light_apply,v.cycloQ_aFrob (fun e => h (Subtype.ext e))]

omit [NumberField F] in
theorem norm_light (g : AbsGal F) : ‖light K k g‖ = 1 := by
  simp [light_apply,norm_pow,(isometry_padicHom K (norm_resChar K)).norm_map_of_map_zero (map_zero _),
    cycloQ_apply]

variable (F)

def lamp : Rows (AbsGal F) K where
  ι := Unit
  row g _ := light K k g
  frame _ := 1
  row_frame := by rintro ⟨⟩; funext ⟨⟩; simp
  continuous_row := continuous_pi fun _ => (light K k).continuous
  norm_row_le g := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => (norm_light ..).le
  act := (algebraMap K _).toMonoidHom.comp (light K k).toMonoidHom
  act_row g h := by funext _; rw [map_mul]; rfl
  right g := algebraMap K _ (light K k g)
  right_row g h := by funext _; rw [map_mul,mul_comm]; rfl
  gram := .refl _ _
  coeff := light K k
  dot_gram := by simp [dotProduct]
  coeff_comm := by simp [mul_comm]
  norm_coeff_le g := (norm_light ..).le
  exists_norm_coeff := ⟨1,norm_light ..⟩

theorem toPrimes : Tendsto (FinPlace.p (K:=F)) cofinite cofinite := by
  simpa only [Function.comp_def, ratEquiv_apply,p_restrict] using
    ratEquiv.injective.tendsto_cofinite.comp (tendsto_restrict (algebraMap ℚ F))

theorem lamp_finite : (lamp F K k).rep.FinitelyRamified := by
  filter_upwards [(toPrimes F).eventually (show ∀ᶠ p in cofinite, p ≠ resChar K by
    simp [eventually_cofinite])]
    with v hv σ hσ
  change algebraMap K (Module.End K (Unit → K)) (light K k (v.loc.galMap σ)) = 1
  have ne : (resChar v.Comp).val ≠ (resChar K).val := by
    rw [resChar_comp]; exact fun e => hv (Subtype.ext e)
  simp [light_apply,cycloQ_inertia ne hσ]

variable {F K}

def badge (i : ClosureHom ℚ F) (L : GField) : AbsGal F →* L.G :=
  L.proj.comp i.galMap.toMonoidHom

/-- Growing normal envelope recording rows and cyclotomic labels. -/
structure Lights (i : ClosureHom ℚ F) (R : Rows (AbsGal F) K)
    (H : OpenSubgroup (AbsGal F)) (k : ℕ) where
  L : ℕ → GField
  mono : Monotone L
  over (n) : LField.of i ≤ (L n).toLField
  growth : ∃ B : ℝ, ∀ n, ((L n).d : ℝ) ≤ Real.exp (B*(n+1))
  fine (n) {g g'} : badge i (L n) g = badge i (L n) g' →
    R.Congr n g g' ∧ (lamp F K k).Congr n g g' ∧ g * g'⁻¹ ∈ H
  clear : ∀ᶠ p in cofinite, ∀ n, (ratEquiv.symm p).Unram (L n)

private theorem unram (L : GField) : ∀ᶠ p in cofinite, (ratEquiv.symm p).Unram L := by
  apply ratEquiv.symm.injective.tendsto_cofinite.eventually
  simpa only [unramOf_algebraMap] using almost_every_unram (algebraMap ℚ L)

/-- Similar construction to `Vertical.Fit.tower`: an envelope plus a fixed kernel. -/
theorem lights (i : ClosureHom ℚ F) {R : Rows (AbsGal F) K}
    (hf : R.rep.FinitelyRamified) (H : OpenSubgroup (AbsGal F)) :
    Nonempty (Lights i R H k) := by
  let B := i.envelope H
  let S := lamp F K k
  let J n := R.kernel n ⊓ S.kernel n
  have jn (n) : (J n).toSubgroup.Normal := by
    change ((R.kernel n).toSubgroup ⊓ (S.kernel n).toSubgroup).Normal
    infer_instance
  let L n := i.envelope (J n) ⊔ B
  refine ⟨{
    L := L
    mono := fun _ _ h => sup_le_sup (i.envelope_antitone (inf_le_inf
      (R.antitone_kernel h) (S.antitone_kernel h))) le_rfl
    over := fun _ => (i.of_le_envelope H).trans (GField.toLField_le.mpr le_sup_right)
    growth := ?_
    fine := ?_
    clear := ?_
  }⟩
  · obtain ⟨a,ha⟩ := R.index_kernel
    obtain ⟨b,hb⟩ := S.index_kernel
    let d := Module.finrank ℚ F
    have hd : 1 ≤ d := Module.finrank_pos
    let c := max d (a*b)
    have hc : 1 ≤ c := hd.trans (le_max_left ..)
    have bp : 1 ≤ B.d := B.d_pos
    refine ⟨Real.log ((c : ℝ)^d * B.d), fun n => ?_⟩
    rw [mul_comm, ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hi : (J n).toSubgroup.index ≤ c ^ n := by
      refine le_trans ?_ (Nat.pow_le_pow_left (le_max_right d (a*b)) _)
      rw [mul_pow]
      exact Subgroup.index_inf_le.trans (Nat.mul_le_mul (ha n) (hb n))
    norm_cast
    rw [mul_pow, pow_right_comm]
    refine (LField.d_sup_le ..).trans (Nat.mul_le_mul
      ((i.d_envelope_le _ (jn n)).trans (Nat.pow_le_pow_left ?_ d))
      (le_self_pow₀ bp (by omega)))
    rw [pow_succ]
    exact Nat.mul_le_mul hi (le_max_left ..)
  · intro n g g' e
    have e' : badge i (L n) g⁻¹ = badge i (L n) g'⁻¹ := by rw [map_inv,map_inv,e]
    have h := i.mem_of_proj_eq (J n) (show i.envelope (J n) ≤ L n from le_sup_left) e'
    rw [inv_inv] at h
    rw [Rows.congr_iff_kernel, Rows.congr_iff_kernel]
    exact ⟨h.1,h.2,i.mem_of_proj_eq H le_sup_right e⟩
  · have good : ∀ᶠ p in cofinite, ∀ w : FinPlace F, w.p = p →
        R.rep.UnramifiedAt w ∧ S.rep.UnramifiedAt w := by
      rw [eventually_cofinite]
      refine ((eventually_cofinite.mp (hf.and (lamp_finite F K k))).image FinPlace.p).subset ?_
      rintro p (hn : ¬ ∀ w, _)
      obtain ⟨w,bad⟩ := not_forall.mp hn
      exact ⟨w,(Classical.not_imp.mp bad).2,(Classical.not_imp.mp bad).1⟩
    filter_upwards [unram B,unram (LField.of i).normal,good] with p hb hn hg n
    refine (GField.unram_sup _ _).mpr ⟨i.unram_envelope _ (jn n) _ hn ?_,hb⟩
    intro w hw σ hσ
    obtain ⟨h,h'⟩ := hg w (by simpa using hw)
    exact ⟨R.ker_act_le n (h σ hσ),S.ker_act_le n (h' σ hσ)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
