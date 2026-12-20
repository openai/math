module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Reed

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

open scoped IsUltrametricDist

scoped instance : IsUltrametricDist (t.J v) where
  dist_triangle_max x y z := by
    simp only [dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro w
    have := IsUltrametricDist.dist_triangle_max (x w) (y w) (z w)
    simp only [dist_eq_norm] at this
    exact this.trans (max_le_max (norm_le_pi_norm (x-y) w) (norm_le_pi_norm (y-z) w))

def disk {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X] (r : ℝ) (h : 0 ≤ r) :
    AddSubgroup X where
  carrier := Metric.closedBall 0 r
  zero_mem' := Metric.mem_closedBall_self h
  add_mem' := by
    intro a b ha hb
    simp only [Metric.mem_closedBall,dist_zero_right] at *
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  neg_mem' := by simp

lemma canvas {s : Set (t.J v)} (hs : IsCompact s) :
    ∃ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) ∧ s ⊆ C := by
  obtain ⟨r,h⟩ := hs.isBounded.subset_closedBall 0
  exact ⟨disk (max 0 r) (le_max_left ..),isCompact_closedBall ..,
    Set.Subset.trans h (Metric.closedBall_subset_closedBall (le_max_right ..))⟩


lemma slide {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [Measure.IsAddRightInvariant μ] (C : AddSubgroup X) {z : X}
    (hz : z ∈ C) (f : X → ℂ) :
    (∫ x in (C : Set X), f (x+z) ∂μ) = ∫ x in (C : Set X), f x ∂μ := by
  have pre : (· + z) ⁻¹' (C : Set X) = C := Set.ext fun _ => C.add_mem_cancel_right hz
  simpa only [pre] using
    (measurePreserving_add_right μ z).setIntegral_preimage_emb
      (Homeomorph.addRight z).measurableEmbedding f (C : Set X)

def chirp (a : v.F) (x : t.J v) := v.ψ (a * t.q v x)

lemma chirp_lc (a : v.F) : IsLocallyConstant (t.chirp v a) :=
  v.isLocallyConstant_ψ.comp_continuous (continuous_const.mul (t.continuous_q v))

lemma chirp_ne (a : v.F) (x : t.J v) : t.chirp v a x ≠ 0 := (v.ψ.val_isUnit _).ne_zero

def stroke (C : AddSubgroup (t.J v)) (a : v.F) :=
  ∫ x in (C : Set (t.J v)), t.chirp v a x ∂(t.breath v)

lemma hue {a : v.F} (ha : a ≠ 0) (c d : v.F) (z y x : t.J v) :
    let b := t.ι v d⁻¹ * z + t.ι v c⁻¹ * y
    t.ping v d z x * (t.chirp v a x * t.ping v c x y) =
      t.chirp v a (x + t.ι v (-a⁻¹) * b) * t.chirp v (-a⁻¹) b := by
  intro b
  simp only [ping_def,chirp,← AddChar.map_add_eq_mul]
  congr 1
  rw [q_add,map_mul,q_ι,cross_right,t.cross_comm v z x]
  have : t.cross v x b = d⁻¹ * t.cross v x z + c⁻¹ * t.cross v x y := by
    rw [show b = _ from rfl,cross_add,cross_right,cross_right]
  rw [this,div_eq_mul_inv,div_eq_mul_inv]
  generalize d⁻¹ = D
  generalize c⁻¹ = E
  field_simp; ring

lemma stroke_master {s : Set v.F} (hs : IsCompact s) {f : t.J v → ℂ}
    (hf : t.Reed v f) {c : v.F} (hc : c ≠ 0) (d : v.F) (z : t.J v) :
    ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        ∀ a : v.F, a ≠ 0 → a⁻¹ ∈ s →
          t.whirl v d (fun x => t.chirp v a x * t.whirl v c f x) z =
          t.stroke v C a * ∫ y,
            t.chirp v (-a⁻¹) (t.ι v d⁻¹ * z + t.ι v c⁻¹ * y) * f y ∂(t.breath v) := by
  let b y := t.ι v d⁻¹ * z + t.ι v c⁻¹ * y
  let shift (u : v.F × t.J v) := t.ι v (-u.1) * b u.2
  have css : Continuous shift :=
    ((t.continuous_ι v).comp continuous_fst.neg).mul
      (continuous_const.add (continuous_const.mul continuous_snd))
  have support : IsCompact (tsupport (t.whirl v c f)) := (hf.whirl hc).supp
  refine ⟨_,support.union ((hs.prod hf.supp).image css), ?_⟩
  intro C hC sub a ha hs'
  let F x y := t.ping v d z x * (t.chirp v a x * (t.ping v c x y * f y))
  let μ := t.breath v
  let ν := μ.restrict (C : Set (t.J v))
  have hF : Continuous (Function.uncurry F) :=
    (t.continuous_ping v d continuous_const continuous_fst).mul
      (((t.chirp_lc v a).continuous.comp continuous_fst).mul
        ((t.continuous_ping v c continuous_fst continuous_snd).mul
          (hf.cont.comp continuous_snd)))
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    have i : Integrable (fun _ => (1 : ℂ)) ν := continuous_const.continuousOn.integrableOn_compact hC
    apply (i.mul_prod hf.integ).mono hF.aestronglyMeasurable
    filter_upwards with p
    simp [Function.uncurry,F,norm_ping,chirp,Spot.norm_ψ]
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂ν := by
      simp only [F, integral_const_mul, μ, ← whirl_def]
      rw [whirl_def]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have e : t.whirl v c f x = 0 := by
        by_contra ne
        exact hx (sub (Or.inl (subset_tsupport _ ne)))
      simp [e]
    _ = ∫ y, ∫ x, F x y ∂ν ∂μ := integral_integral_swap hi
    _ = _ := ?_
  rw [← integral_const_mul]
  unfold μ
  congr 1
  funext y
  by_cases e : f y = 0
  · simp [F,e]
  have h : t.ι v (-a⁻¹) * b y ∈ C := sub (Or.inr
    (Set.mem_image_of_mem shift (Set.mk_mem_prod hs' (subset_tsupport _ e))))
  rw [stroke,← slide μ C h (t.chirp v a), ← integral_mul_const]
  change (∫ x in (C : Set (t.J v)), F x y ∂μ) = _
  congr 1
  funext x
  simpa only [F,b,mul_assoc] using congrArg (· * f y) (t.hue v ha c d z y x)

lemma stroke_stable {s : Set v.F} (hs : IsCompact s) :
    ∃ R : v.F → ℂ, ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        ∀ a : v.F, a ≠ 0 → a⁻¹ ∈ s → t.stroke v C a = R a := by
  have h := lc_eventually (f := fun y b => v.ψ (-b * t.q v y))
    (v.isLocallyConstant_ψ.comp_continuous <|
      continuous_snd.neg.mul ((t.continuous_q v).comp continuous_fst)) hs 0
  simp only [q_zero,mul_zero,AddChar.map_zero_eq_one] at h
  obtain ⟨r,hr,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let D := Metric.closedBall (0 : t.J v) r
  have hc : IsCompact D := isCompact_closedBall ..
  have ho : IsOpen D := IsUltrametricDist.isOpen_closedBall _ hr.ne'
  let μ := t.breath v
  have m : (μ.real D : ℂ) ≠ 0 := by
    have : 0 < μ.real D :=
      ENNReal.toReal_pos (ho.measure_pos μ ⟨0,Metric.mem_closedBall_self hr.le⟩).ne'
        (hc.measure_ne_top)
    exact_mod_cast this.ne'
  let f : t.J v → ℂ := D.indicator 1
  obtain ⟨S,k,g⟩ := t.stroke_master v hs (f:=f) (t.reed_ind v hc ho) one_ne_zero 1 0
  refine ⟨fun a => t.whirl v 1 (fun x => t.chirp v a x * t.whirl v 1 f x) 0 / μ.real D,
    S,k, fun C hC sub a ha ah => (eq_div_iff m).mpr ?_⟩
  rw [g C hC sub a ha ah]
  congr 1
  have : (fun y => t.chirp v (-a⁻¹) y * f y) = D.indicator 1 := by
    funext y
    by_cases hy : y ∈ D
    · rw [chirp, hs' hy _ ah,one_mul]
    · simp [f,hy]
  simp only [mul_zero,zero_add,inv_one,map_one,one_mul,this]
  rw [integral_indicator ho.measurableSet]
  simp [μ]

@[no_expose] def strike (a : v.F) : ℂ :=
  (t.stroke_stable v (isCompact_singleton (x:=a⁻¹))).choose a

lemma strike_stableInv {s : Set v.F} (hs : IsCompact s) :
    ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        ∀ a : v.F, a ≠ 0 → a⁻¹ ∈ s → t.stroke v C a = t.strike v a := by
  obtain ⟨R,S,k,g⟩ := t.stroke_stable v hs
  refine ⟨S,k, fun C hC sub a ha ah => ?_⟩
  obtain ⟨T,hT,h⟩ := (t.stroke_stable v (isCompact_singleton (x:=a⁻¹))).choose_spec
  obtain ⟨D,hD,sub'⟩ := t.canvas v (k.union hT)
  rw [g C hC sub a ha ah, ← g D hD (fun _ p => sub' (Or.inl p)) a ha ah]
  exact h D hD (fun _ p => sub' (Or.inr p)) a ha rfl

lemma strike_stable {s : Set v.F} (hs : IsCompact s) (hn : ∀ a ∈ s, a ≠ 0) :
    ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        ∀ a ∈ s, t.stroke v C a = t.strike v a := by
  obtain ⟨S,k,h⟩ := t.strike_stableInv v (hs.image_of_continuousOn (continuousOn_id.inv₀ hn))
  exact ⟨S,k,fun C hC sub a ha => h C hC sub a (hn a ha) ⟨a,ha,rfl⟩⟩

lemma strike_stable1 {a : v.F} (ha : a ≠ 0) :
    ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        t.stroke v C a = t.strike v a := by
  obtain ⟨S,k,h⟩ := t.strike_stableInv v (isCompact_singleton (x:=a⁻¹))
  exact ⟨S,k,fun C hC sub => h C hC sub a ha rfl⟩

lemma master {a : v.F} (ha : a ≠ 0) {f : t.J v → ℂ} (hf : t.Reed v f)
    {c : v.F} (hc : c ≠ 0) (d : v.F) (z : t.J v) :
    t.whirl v d (fun x => t.chirp v a x * t.whirl v c f x) z =
      t.strike v a * ∫ y,
        t.chirp v (-a⁻¹) (t.ι v d⁻¹ * z + t.ι v c⁻¹ * y) * f y ∂(t.breath v) := by
  obtain ⟨_,k,h⟩ := t.stroke_master v (isCompact_singleton (x:=a⁻¹)) hf hc d z
  obtain ⟨_,i,g⟩ := t.strike_stable1 v ha
  obtain ⟨C,hC,sub⟩ := t.canvas v (k.union i)
  rw [h C hC (fun _ p => sub (Or.inl p)) a ha rfl,
      g C hC (fun _ p => sub (Or.inr p))]

lemma strike_ne {a : v.F} (ha : a ≠ 0) : t.strike v a ≠ 0 := by
  intro h
  let D := Metric.closedBall (0 : t.J v) 1
  let f : t.J v → ℂ := D.indicator 1
  have hf : t.Reed v f := t.reed_ind v (isCompact_closedBall ..)
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero)
  have g : (fun x => t.chirp v a x * t.whirl v 1 f x) = (fun _ => 0) := by
    apply whirl_inj ((hf.whirl one_ne_zero).mul (t.chirp_lc v a)) (t.reed_zero v) one_ne_zero
    rw [whirl_zero]
    funext z
    rw [t.master v ha hf one_ne_zero,h,zero_mul]
  have e : f = (fun _ => 0) := by
    apply whirl_inj hf (t.reed_zero v) one_ne_zero
    rw [whirl_zero]
    exact funext fun z => (mul_eq_zero.mp (congrFun g z)).resolve_left (t.chirp_ne v a z)
  simpa [f,D] using congrFun e 0

lemma strike_scale {a : v.F} (ha : a ≠ 0) (u : (t.J v)ˣ) :
    v.mass (t.q v u.val) * t.strike v (a * t.q v u.val) = t.strike v a := by
  obtain ⟨_,k,h⟩ := t.strike_stable1 v ha
  obtain ⟨T,i,g⟩ := t.strike_stable1 v (mul_ne_zero ha (t.q_unit v u))
  let e := Homeomorph.smul (α:=t.J v) u
  obtain ⟨C,hC,sub⟩ := t.canvas v (k.union (i.image e.continuous))
  let D := C.comap (AddMonoidHom.mulLeft u.val)
  have hD : IsCompact (D : Set (t.J v)) := e.isCompact_preimage.mpr hC
  have subD : T ⊆ D := fun x hx => sub (Or.inr (Set.mem_image_of_mem e hx))
  rw [← g D hD subD, ← h C hC (fun _ p => sub (Or.inl p)),stroke,stroke]
  conv_rhs => rw [t.scale_setIntegral v u]
  simp only [chirp,map_mul,mul_assoc]
  rfl

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
