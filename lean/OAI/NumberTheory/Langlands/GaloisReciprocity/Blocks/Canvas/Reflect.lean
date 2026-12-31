module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Profile
public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Normalization

/-! Packaging the general canvas conclusions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

open WeightMonodromy.Joint _root_.MeasureTheory PNT

namespace Canvas

open MeasureTheory.Langlands

open LAG

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
variable {G K : Type} [Group G] [Coord ℂ G] [Group K]
variable {c : Canvas F G K} {ι : QpBar p ≃+* ℂ}
variable [NumberField F] {s : Set (FinPlace F)}

def Clean (c : Canvas F G K) (s : Set (FinPlace F)) : Prop :=
  ∀ v ∈ s, ∀ g ∈ AbsGal.inertia _, c.r (v.loc.galMap g) = 1

omit [Coord ℂ G] in
lemma Clear.clean (cl : c.Clear s) : c.Clean s := by
  intro v hv g hg
  have ht := cl (ClosureHom.id F).level v hv g hg
  simpa using ht

section

variable [PeriodRings] [TopologicalSpace G] [TopologicalSpace K]

variable [BlockPurity]

omit [TopologicalSpace G] [TopologicalSpace K] in
lemma Rich.arith {Y : FRep ℂ G} {b} (hy : c.Rich ι Y b)
    (hs : (c.source ι Y).Simple) : (c.source ι Y).arithWeight = b := by
  obtain ⟨e, info⟩ := BlockPurity.simple ι hy.geom hs
  have w := hasWeight_of_info (hy.geom.eventually_good.mono info)
  exact e.trans (congrArg _ (neg_inj.mp (w.unique hy.wt hs.dim_pos)))

lemma Ready.package (h : c.Ready ι) (cl : c.Clean s)
    {Y : FRep ℂ G} {b} (hy : c.Rich ι Y b) {X : FRep ℂ K}
    (hs : X.Simple) (e : X.Iso (Y.comp c.i)) : c.Packaging ι s X b Y := by
  have se := (h.simple hy).mp (e.simple.mp hs)
  refine ⟨hy.alg, e, hy.deg, se, hy.geom, hy.arith se, fun v hv g hg => ?_⟩
  change ((Y.map ι.symm.toRingHom).ρ (c.r (v.loc.galMap g))) = 1
  rw [cl v hv g hg, map_one]

variable [RegularGroup ℂ G] [Affine ℂ G] [CompatibleTopology ℂ G]
variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
variable [GeoAPI] [CompactGeneration]

lemma Ready.profile (h : c.Ready ι) (hw : Regular ℂ c.w) (cl : c.Clear s) :
    c.Profile ι s := by
  refine ⟨hw, h.w_central, cl, h.pieced_i, h.component, h.pieced_r, h.near_one, h.field, ?_⟩
  intro R l e X hs hc
  have : CompactSpace (c.KZone R) := isCompact_iff_compactSpace.mp (h.closed R).isCompact
  have hz := h.zone e
  obtain ⟨b, Y, hy, ey⟩ := hz.lift hs hc
  refine ⟨b, fun n => ⟨_, hz.package ?_ (hz.twist hy n) hs (by rwa [hz.twist_i])⟩⟩
  exact fun v hv g hg => Subtype.ext (cl l v hv g hg)

end

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

open Window

lemma moments {k : FinPlace F → K} (h : HasFixedCharacterLaw s k) :
    letI := borel K
    letI : BorelSpace K := ⟨rfl⟩
    Moments (ideals F) s k := by
  let := borel K
  let : BorelSpace K := ⟨rfl⟩
  intro P hc hP
  obtain ⟨C, hC, E⟩ := h P hc hP
  refine ⟨C * (1 + Real.log 2), by positivity, fun X hX => ?_⟩
  have e : C * (1 + Real.log 2) * err X = C * twistedError 0 X := by
    simp only [err, twistedError, abs_zero, add_zero]
    ring
  rw [e, show ∫ x, (P x).re ∂haarProb K = (∫ x, P x ∂haarProb K).re from integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply le_trans _ (E 0 X hX)
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  have hi (v) : (s.indicator (P ∘ k) v).re = s.indicator (fun i => (P (k i)).re) v := by
    by_cases hv : v ∈ s <;> simp [hv]
  simp only [Size.theta, Complex.sub_re, Complex.re_sum, Complex.real_smul, Complex.ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one, intervalIntegral.integral_const,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hi, sub_zero]
  exact le_rfl

open MulAut (conj)
variable [TopologicalSpace G] [PeriodRings]
variable (h : c.Ready ι)
include h

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma Ready.decomposition (cl : c.Clear s) (v) (hv : v ∈ s) (t) :
    conj (c.r (v.loc.galMap t)) (c.fro v) = c.fro v := by
  have ht := cl.clean v hv (t * AbsGal.aFrob v.Comp * t⁻¹ * (AbsGal.aFrob _)⁻¹) (by
    change (AbsGal.degree _) _ = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (AbsGal.degree _ t)]
    group)
  simp only [map_mul, map_inv, mul_inv_eq_one] at ht
  rw [MulAut.conj_apply, fro, ← mul_assoc _ (c.w _), ← (h.w_central _ _).eq,
    mul_assoc, mul_assoc]
  rw [mul_assoc] at ht
  exact congrArg _ ht

variable [RegularGroup ℂ G] [Affine ℂ G]

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma Ready.connected
    (factor : ∀ g, ∃ z d, c.N d = 1 ∧ c.w z * d = g)
    (x : G) (z : AbsGal F) (k : K) :
    Represents c.i piece c.r x z k ↔
      ∃ a : G, piece a = 1 ∧ c.N a = 1 ∧
        conj a (conj (c.r z) x) = c.i k := by
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨t, d, hd, ed⟩ := factor (a * (c.r z)⁻¹)
    have e' : c.w t * (d * c.r z) = a := by rw [← mul_assoc, ed, inv_mul_cancel_right]
    refine ⟨d, ?_, hd, ?_⟩
    · rw [← e', map_mul, piece_w, one_mul, map_mul, mul_eq_right] at ha
      exact ha
    · rw [← e', map_mul, MulAut.mul_apply, MulAut.conj_apply, (h.w_central _ _).eq,
        mul_inv_cancel_right, map_mul, MulAut.mul_apply] at e
      exact e
  · rintro ⟨a, ha, -, e⟩
    exact ⟨a * c.r z, by simp [ha], by rw [map_mul, MulAut.mul_apply, e]⟩

variable [CompatibleTopology ℂ G] [TopologicalSpace.MetrizableSpace K]
variable [GeoAPI] [CompactGeneration]

lemma Ready.reflect (cl : c.Clear s)
    (factor : ∀ g, ∃ z d, c.N d = 1 ∧ c.w z * d = g)
    (k : FinPlace F → K)
    (cg : ∀ v ∈ s, IsConj (c.fro v) (c.i (k v)))
    (law : ∀ u ∈ cofinite, u ⊆ s → HasFixedCharacterLaw u k) :
    c.Reflection s := by
  refine ⟨fun v hv => ?_, fun v => h.connected factor _, ?_⟩
  · obtain ⟨a, e⟩ := isConj_iff.mp (cg v hv)
    have q := congrArg c.N e
    rw [map_mul, map_mul, map_inv, h.N_i, mul_comm (c.N a), mul_inv_cancel_right] at q
    exact q
  intro l hf u hu hu'
  let := borel K
  let : BorelSpace K := ⟨rfl⟩
  exact Moments.haar _ _ _ (moments (law u hu hu')) h.pieced_i h.pieced_r
    (fun g => (h.component g).mp) h.connected_conj hf
    (fun v hv => h.decomposition cl v (hu' hv)) (fun v hv => cg v (hu' hv))
