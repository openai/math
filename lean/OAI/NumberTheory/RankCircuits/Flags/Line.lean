/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.RankCircuits.NSA.MeasureOps
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open HMeasure Growth Tally

namespace Mesh

def ticks (e a b : ℝ) := Finset.Ioc ⌊a/e⌋ ⌊b/e⌋

variable {e a b : ℝ} (p : 0 < e)

include p in
theorem mem {i : ℤ} : i ∈ ticks e a b ↔ a < i*e ∧ i*e ≤ b := by
  rw [ticks,Finset.mem_Ioc,Int.floor_lt,Int.le_floor,div_lt_iff₀ p,le_div_iff₀ p]

def measure (p : 0 < e) (a b : ℝ) : FMeasure ℝ :=
  ((FMeasure.count (ticks e a b)).density (fun _ => e) (fun _ _ => p.le)).map (fun i => i*e)

theorem measure_supp {t} (ht : t ∈ (measure p a b).supp) : a < t ∧ t ≤ b := by
  contrapose! ht
  rw [FMeasure.mem_supp_iff,not_not,FMeasure.weight,measure,FMeasure.eval_map,
    FMeasure.eval_density,FMeasure.eval_count]
  exact Finset.sum_eq_zero fun i hi => by
    rw [ite_eq_right ?_, mul_zero]
    rintro rfl
    obtain ⟨x, y⟩ := (mem p).mp hi
    exact (ht x).not_ge y

theorem measure_card_le : ((measure p a b).supp.card : ℝ) * e ≤ (measure p a b).mass := by
  simp only [measure,FMeasure.mass_map,FMeasure.mass_density,FMeasure.eval_count,
    Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ p.le
  norm_cast
  refine le_trans (Finset.card_le_card (t := (ticks e a b).image (fun i : ℤ => i*e)) ?_)
    Finset.card_image_le
  intro t ht
  contrapose! ht
  rw [FMeasure.mem_supp_iff,not_not,FMeasure.weight,FMeasure.eval_map,
    FMeasure.eval_density,FMeasure.eval_count]
  exact Finset.sum_eq_zero fun i hi => by
    rw [ite_eq_right (fun h => ht (Finset.mem_image.mpr ⟨i,hi,Eq.symm h⟩)),mul_zero]

theorem floor_bounds (p : 0 < e) (x : ℝ) :
    (⌊x/e⌋ : ℝ)*e ≤ x ∧ x < ((⌊x/e⌋ : ℝ)+1)*e :=
  ⟨(le_div_iff₀ p).mp (Int.floor_le _), (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)⟩

theorem measure_mass :
    |(measure p a b).mass - max (b-a) 0| ≤ e := by
  simp only [measure,FMeasure.mass_map,FMeasure.mass_density,FMeasure.eval_count,
    Finset.sum_const,nsmul_eq_mul,ticks,Int.card_Ioc]
  cash [floor_bounds p a,floor_bounds p b]

theorem measure_restrict {c d : ℝ} (h : c ≤ a) (k : b ≤ d) (f) :
    (measure p a b).eval f =
      (measure p c d).eval (fun x => if a < x ∧ x ≤ b then f x else 0) := by
  have z : (ticks e c d).filter (fun i : ℤ => a < i*e ∧ i*e ≤ b) = ticks e a b := by
    ext i
    rw [Finset.mem_filter,mem p,mem p,and_iff_right_iff_imp]
    exact fun ⟨x,y⟩ => ⟨h.trans_lt x,y.trans k⟩
  simp [measure,mul_ite,← Finset.sum_filter,z]

theorem measure_id :
    ∃ x, |x - (a+b)/2| ≤ e ∧
      (measure p a b).eval (fun t => t) = (measure p a b).mass * x := by
  let m := ⌊a/e⌋ + ⌊b/e⌋ + 1
  let x := (m : ℝ) * e / 2
  refine ⟨x, by cash [floor_bounds p a,floor_bounds p b], ?_⟩
  rw [← FMeasure.eval_const]
  simp only [measure,FMeasure.eval_map,FMeasure.eval_density,FMeasure.eval_count]
  have k : ∀ i ∈ ticks e a b, m - i ∈ ticks e a b := by
    simp only [ticks,Finset.mem_Ioc]
    intros; omega
  have h : ∑ i ∈ ticks e a b, e * (i * e) =
      ∑ i ∈ ticks e a b, e * ((↑(m-i) : ℝ) * e) :=
    Finset.sum_nbij' (m - ·) (m - ·) k k (by simp) (by simp) (by simp)
  have z : (∑ i ∈ ticks e a b, e * (i * e)) + (∑ i ∈ ticks e a b, e * ((↑(m-i) : ℝ) * e)) =
      2 * (∑ _ ∈ ticks e a b, e*x) := by
    focus_sum; intro; cash
  cash -zeta

end Mesh

namespace Scale
variable {G : Scale}

@[internal] def tickMeasure {e : ℝˢ} (p : 0 < e) (a b : ℝˢ) : HMeasure ℝˢ :=
  ★(Mesh.measure p a b)

def mesh (_ : Scale) := horizonH⁻¹

theorem mesh_spec (G : Scale) : 0 < G.mesh ∧ G.Tiny G.mesh := by unfold mesh; trop [G.below]

/-- Grid measure on (a,b], with moderation arguments to enable
`ModMass` instance synthesis. -/
def line (G : Scale) (a b : ℝˢ) (_ : G.Mod a) (_ : G.Mod b) :=
  tickMeasure G.mesh_spec.1 a b

@[legal] theorem legal_line : Legal (line G) := by unfold line; legal

variable {a b c d : ℝˢ}

theorem line_supp {ma mb} {t} (h : t ∈ supp (G.line a b ma mb)) : a < t ∧ t ≤ b := by
  unfold line at h
  standardize with h
  exact Mesh.measure_supp _ h

@[trop_trigger mass]
theorem line_mass_approx (ma mb) :
    mass (G.line a b ma mb) =ₐ[G.v] max (b-a) 0 := by
  have : |mass (G.line a b ma mb) - max (b-a) 0| ≤ G.mesh := by
    unfold line; standardize; exact Mesh.measure_mass _
  rtrop [G.mesh_spec]

instance (ma mb) : G.ModMass (G.line a b ma mb) := ⟨by trop⟩

instance (ma mb) : SlimSupport (G.line a b ma mb) := by
  rw [slim_iff]
  have : (HFinset.card (supp (G.line a b ma mb)) : ℝˢ) * horizonH⁻¹ ≤ mass (G.line a b ma mb) := by
    change _ * G.mesh ≤ _
    unfold line
    standardize
    exact Mesh.measure_card_le _
  trop [G.below]

theorem res_line_mass (ma mb) :
    G.res (mass (G.line a b ma mb)) = max (G.res b-G.res a) 0 := by rtrop

theorem reval_line_restrict (ma mb mc md) (h : c ≤ a) (k : b ≤ d)
    {f : ℝˢ → G.R} (lf : Legal f) :
    reval (G.line a b ma mb) f =
      reval (G.line c d mc md) (fun t => if a < t ∧ t ≤ b then f t else 0) := by
  obtain ⟨g,e⟩ := lf.approxRes_on (G.line a b ma mb + G.line c d mc md)
  have w := reval_approx_on (G.line a b ma mb) (by legal) (fun i hi => e i (by rw [supp_add]; exact HFinset.mem_union.mpr (.inl hi)))
  rw [show heval (G.line a b ma mb) g = heval (G.line c d mc md)
    (fun t => if a < t ∧ t ≤ b then g t else 0) by
      unfold line; standardize with h k
      rw [Mesh.measure_restrict _ h k]
      congr 1; funext x; congr] at w
  have z := reval_approx_on (G.line c d mc md)
    (g := fun t => if a < t ∧ t ≤ b then g t else 0)
    (f := fun t => if a < t ∧ t ≤ b then f t else 0)
    (by legal) (by intro t ht; split; exact e _ (by rw [supp_add]; exact HFinset.mem_union.mpr (.inr ht)); rtrop only)
  rtrop only [w,z]

theorem reval_line_const (ma mb) (x : G.R) :
    reval (G.line a b ma mb) (fun _ => x) = max (G.res b-G.res a) 0 * x :=
  by rw [reval_const (G.line a b ma mb) x,res_line_mass]

theorem reval_line_id (ma mb) :
    reval (G.line a b ma mb) G.res =
      max (G.res b-G.res a) 0 * ((G.res a + G.res b)/2) := by
  rw [reval_res_on _ (g := fun t => t) (by legal) (fun t e => by trop [line_supp e])]
  obtain ⟨x,h,k⟩ : ∃ x, |x - (a+b)/2| ≤ G.mesh ∧
      heval (G.line a b ma mb) (fun t => t) = mass (G.line a b ma mb) * x := by
    unfold line; standardize; exact Mesh.measure_id _
  have hx : G.Mod x := by trop [G.mesh_spec]
  have e : G.res x = (G.res a + G.res b)/2 := by rtrop [G.mesh_spec]
  rw [k,res_mul (G.mod_mass _) hx,res_line_mass,e]

end Scale
end OAI.NumberTheory.RankCircuits.NSA
