module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Gauss
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Twin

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

lemma mass_pos {x : v.F} (hx : x ≠ 0) : 0 < v.mass x :=
  pow_pos (norm_pos_iff.mpr hx) _

lemma mass_mul (x y : v.F) : v.mass (x*y) = v.mass x * v.mass y := by
  simp [Spot.mass, mul_pow]

lemma wash {b : v.F} (hb : b ≠ 0) (S : Set v.F) (f : v.F → ℂ) :
    (∫ x in (b * ·) '' S, f x ∂Measure.addHaar) =
      v.mass b * ∫ x in S, f (b*x) ∂Measure.addHaar := by
  have e : MeasurableEmbedding (b * ·) :=
    (Homeomorph.smul (α:=v.F) (Units.mk0 b hb)).measurableEmbedding
  have h := e.setIntegral_map (μ:=Measure.addHaar) f ((b * ·) '' S)
  have m := mass_pos v hb
  rw [Set.preimage_image_eq _ e.injective, Spot.map_mul_measure _ _ hb,Measure.restrict_smul,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr m).le,Complex.real_smul,
      Complex.ofReal_inv] at h
  exact (inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr m.ne')).mp h

def pulse (S : Set v.F) (a : v.F) (x : t.J v) :=
  ∫ y in S, t.chirp v (a*y) x ∂Measure.addHaar

lemma pulse_scale (S : Set v.F) (u : (t.J v)ˣ) (a : v.F) :
    t.pulse v ((t.q v u.val * ·) '' S) a =
      (fun x => v.mass (t.q v u.val) * t.pulse v S a (u.val * x)) := by
  funext x
  rw [pulse,pulse,wash _ (t.q_unit v u)]
  simp only [chirp,map_mul]
  congr 2
  funext y
  congr 1
  ring

lemma pulse_compact (hs : ¬ t.Split v) (D : AddSubgroup v.F)
    (hD : (D : Set v.F) ∈ 𝓝 0) {a : v.F} (ha : a ≠ 0) :
    HasCompactSupport (t.pulse v D a) := by
  obtain ⟨C,h⟩ := v.bounded_dual hD
  refine .of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt (C / ‖a‖)))
    fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀' (norm_pos_iff.mpr ha)).mpr ?_)
  rw [← t.anisotropic v hs, ← norm_mul]
  apply h
  intro y hy
  apply mul_right_cancel₀ hx
  rw [one_mul,pulse,← integral_const_mul]
  conv_rhs => rw [← slide _ D hy]
  congr 1
  funext z
  rw [chirp,chirp,← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma wash_pulse (S : Set v.F) (hS : IsCompact S) (a : v.F) (C : AddSubgroup (t.J v))
    (hC : IsCompact (C : Set (t.J v))) (sub : tsupport (t.pulse v S a) ⊆ C) :
    IntegrableOn (fun x => t.stroke v C (a*x)) S Measure.addHaar ∧
    (∫ x in S, t.stroke v C (a*x) ∂Measure.addHaar) =
      ∫ y, t.pulse v S a y ∂(t.breath v) := by
  have hi : Integrable (Function.uncurry (fun x y => t.chirp v (a*x) y))
      ((Measure.addHaar.restrict S).prod ((t.breath v).restrict (C : Set (t.J v)))) := by
    rw [Measure.prod_restrict]
    exact (v.continuous_ψ.comp ((continuous_const.mul continuous_fst).mul
      ((t.continuous_q v).comp continuous_snd))).continuousOn.integrableOn_compact (hS.prod hC)
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (f := t.pulse v S a)
    fun x hx => by_contra fun h => hx (sub (subset_tsupport _ h))

lemma rim (hs : ¬ t.Split v) :
    ∃ A : Set v.F, IsCompact A ∧ IsOpen A ∧ 1 ∈ A ∧ (∀ x ∈ A, x ≠ 0) ∧
      ∀ a : v.F, a ≠ 0 →
        IntegrableOn (fun x => t.strike v (a*x)) A Measure.addHaar ∧
        (∫ x in A, t.strike v (a*x) ∂Measure.addHaar) = 0 := by
  obtain ⟨y,hy,hy'⟩ := NormedField.exists_norm_lt v.F one_pos
  let u := t.ιU v (Units.mk0 y (norm_pos_iff.mp hy))
  let b := t.q v u.val
  have bn : b ≠ 0 := t.q_unit v u
  have hb : ‖b‖ < 1 := by
    change ‖t.q v (t.ι v y)‖ < _
    rw [q_ι,norm_pow]
    exact pow_lt_one₀ hy.le hy' (by decide)
  let S := Metric.closedBall (0 : v.F) 1
  let T := (b * ·) '' S
  have k : IsCompact S := isCompact_closedBall ..
  have o : IsOpen S := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have k' : IsCompact T := k.image (continuous_const.mul continuous_id')
  have o' : IsOpen T :=
    (Homeomorph.smul (α:=v.F) (Units.mk0 b bn)).isOpenMap _ o
  have tiny : ∀ x ∈ T, ‖x‖ < 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa [S] using hx)).trans_lt hb
  have sub : T ⊆ S := fun x hx => by simpa [S] using (tiny x hx).le
  let A := S \ T
  have z : ∀ x ∈ A, x ≠ 0 := by
    rintro _ ⟨-,hx⟩ rfl
    exact hx ⟨0,by simp [S],mul_zero _⟩
  have hA : IsCompact A := k.diff o'
  refine ⟨A,hA,o.sdiff k'.isClosed, ⟨by simp [S], fun h => by simpa using tiny 1 h⟩,
    z, fun a ha => ?_⟩
  obtain ⟨W,hW,g⟩ := t.strike_stable v (hA.image (f:=(a * ·)) (by fun_prop)) (by
    rintro _ ⟨x,hx,rfl⟩
    exact mul_ne_zero ha (z _ hx))
  have P : HasCompactSupport (t.pulse v S a) :=
    t.pulse_compact v hs (disk 1 zero_le_one) (Metric.closedBall_mem_nhds _ one_pos) ha
  have st : t.pulse v T a = _ := t.pulse_scale v S u a
  have Q : HasCompactSupport (t.pulse v T a) := by
    rw [st]
    exact (P.comp_homeomorph (Homeomorph.smul u)).mul_left
  obtain ⟨C,hC,sub'⟩ := t.canvas v (hW.union (IsCompact.union P Q))
  have e : Set.EqOn (fun x => t.stroke v C (a*x)) (fun x => t.strike v (a*x)) A :=
    fun x hx => g C hC (fun _ p => sub' (Or.inl p)) _ ⟨x,hx,rfl⟩
  obtain ⟨i,p⟩ := t.wash_pulse v S k a C hC (fun _ h => sub' (Or.inr (Or.inl h)))
  obtain ⟨-,q⟩ := t.wash_pulse v T k' a C hC (fun _ h => sub' (Or.inr (Or.inr h)))
  refine ⟨(i.mono_set Set.sdiff_subset).congr_fun e hA.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hA.measurableSet e]
  dsimp only [A]
  rw [setIntegral_sdiff k'.measurableSet i sub,p,q,st,integral_const_mul,
      ← t.scale_integral v u, sub_self]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
