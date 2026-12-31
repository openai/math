module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.SurfaceLines
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormComponentTopology
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricIntegral
import OAI.NumberTheory.Langlands.Profile.ConvDense
import OAI.NumberTheory.Langlands.Profile.Continuous

/-!
# Completing a system of lines from continuous profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {R : Arith}

namespace Lines

/-- A line family only on continuous profiles. -/
structure Smooth (path : Profile G → ℝ → R.UnitForm) : Prop where
  mono {p : Profile G} : Continuous p → Monotone (path p)
  path_zero {p : Profile G} : Continuous p → path p 0 = 0
  path_add {p : Profile G} : Continuous p → ∀ s t, path p (s+t) = path p s + path p t
  deg {p : Profile G} : Continuous p → ∀ t, (path p t).deg = p.mass * t
  scale {p : Profile G} : Continuous p → ∀ (c : ℝ≥0) t, path (c • p) t = path p (c*t)
  add {p q : Profile G} : Continuous p → Continuous q →
    ∀ t, path (p + q) t = path p t + path q t
  lub {p q : Profile G} : Continuous p → Continuous q →
    IsLUB {path p (-1), path q (-1)} (path (p ⊓ q) (-1))

namespace Smooth

variable {f : Profile G → ℝ → R.UnitForm} (h : Smooth f) {p q : Profile G}


private theorem lub_metric {P : R.G} (X Y Z : Form P) :
    IsLUB {X,Y} Z ↔ X ≤ Z ∧ Y ≤ Z ∧ edist X Y = edist X Z + edist Y Z := by
  refine ⟨fun h => ⟨h.1 (by simp), h.1 (by simp), Form.edist_lub h⟩, ?_⟩
  rintro ⟨hx,hy,he⟩
  obtain ⟨W,hw⟩ := Form.exists_lub_of_edist_lt (Form.edist_lt_of_common_upper hx hy)
  have hx' : X ≤ W := hw.1 (by simp)
  have hy' : Y ≤ W := hw.1 (by simp)
  have hw' : W ≤ Z := hw.2 (by simpa [upperBounds] using And.intro hx hy)
  rw [Form.edist_lub hw] at he
  have ee := congrArg ENNReal.toReal he
  have hr {A B : Form P} (h : A ≤ B) :
      (edist A B).toReal = B.deg - A.deg := by
    rw [Form.edist_of_le h, ENNReal.toReal_ofReal (sub_nonneg.mpr (Form.deg_mono h))]
  rw [ENNReal.toReal_add (Form.edist_lt_of_le hx').ne (Form.edist_lt_of_le hy').ne,
    ENNReal.toReal_add (Form.edist_lt_of_le hx).ne (Form.edist_lt_of_le hy).ne,
    hr hx,hr hx',hr hy,hr hy'] at ee
  have : W = Z := edist_eq_zero.mp (by
    rw [Form.edist_of_le hw', ENNReal.ofReal_eq_zero]; linarith)
  exact this ▸ hw

include h

private theorem edist_add (hp : Continuous p) (hq : Continuous q) (t) :
    edist (f p t) (f (p+q) t) = ENNReal.ofReal (q.mass * |t|) := by
  have hpq : Continuous (p+q) := hp.add hq
  rcases le_total 0 t with ht|ht
  · have he : f p t ≤ f (p+q) t := by
      rw [h.add hp hq]
      exact le_add_of_nonneg_right ((h.path_zero hq).ge.trans (h.mono hq ht))
    rw [Form.edist_of_le he,h.deg hpq,h.deg hp,Profile.mass_add,
      add_mul,add_sub_cancel_left,abs_of_nonneg ht]
  · have he : f (p+q) t ≤ f p t := by
      rw [h.add hp hq]
      exact add_le_of_nonpos_right ((h.mono hq ht).trans (h.path_zero hq).le)
    rw [edist_comm,Form.edist_of_le he,h.deg hpq,h.deg hp,Profile.mass_add,
      add_mul,abs_of_nonpos ht]
    congr 1; ring

private theorem uniform (t) :
    UniformContinuous (fun p : {p : Profile G // Continuous p} => f p.val t) := by
  apply LipschitzWith.uniformContinuous (K := Real.toNNReal |t|)
  rintro ⟨p,hp⟩ ⟨q,hq⟩
  apply (edist_triangle_right _ _ (f (p ⊔ q) t)).trans
  have hs {p q : Profile G} (hp : Continuous p) (hq : Continuous q) :
      edist (f p t) (f (p ⊔ q) t) = ENNReal.ofReal ((q - p).mass * |t|) := by
    rw [sup_comm, ← Profile.sub_add_eq_sup,add_comm]
    exact h.edist_add hp ((hq.sub hp).sup continuous_const) t
  change edist (f p t) _ + edist (f q t) _ ≤ ENNReal.ofReal |t| * edist p q
  rw [hs hp hq,sup_comm,hs hq hp,← ENNReal.ofReal_add
      (mul_nonneg (Profile.mass_nonneg _) (abs_nonneg t))
      (mul_nonneg (Profile.mass_nonneg _) (abs_nonneg t)), ← add_mul,
    edist_comm p q, edist_dist q p,Profile.dist_eq_mass_sub_add,
    ← ENNReal.ofReal_mul (abs_nonneg t),mul_comm]

omit h
variable [SecondCountableTopology G] [T2Space G]

private theorem dense : Dense {p : Profile G | Continuous p} :=
  fun z => closure_minimal (s := {p : Profile G | p.Jordan}) (by
    intro p hp
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨g,hg,-,-,hd⟩ := Profile.exists_continuous_minorant
      ((show p.Jordan from hp).mono fun x hx => hx.lowerSemicontinuousAt) he
    exact ⟨g,hg,(dist_comm ..).trans_lt hd⟩) isClosed_closure (Profile.dense_jordan z)


include h
theorem extend [R.FormComplete] :
    ∃ L : Lines G R, ∀ p : Profile G, Continuous p → ∀ t, L.path p t = f p t := by
  let : ContinuousAdd R.UnitForm :=
    ⟨(Form.isometry_reframe (tLUnit _)).continuous.comp Form.uniformContinuous_tensor.continuous⟩
  let F t := dense.extend (fun p => f p.val t)
  have hc t : Continuous (F t) := (dense.uniformContinuous_extend (h.uniform t)).continuous
  have eq p (hp : Continuous (p : Profile G)) t : F t p = f p t :=
    dense.extend_eq (h.uniform t).continuous ⟨p,hp⟩
  have d := (dense (G := G)).denseRange_val
  refine ⟨{ path := fun p t => F t p
            mono := ?_
            path_zero := ?_
            path_add := ?_
            deg := ?_
            scale := ?_
            add := ?_
            lub := ?_ }, eq⟩
  · intro p s t hst
    induction p using d.induction_on
    · exact isClosed_le (hc _) (hc _)
    · rename_i p
      dsimp only
      rw [eq _ p.2, eq _ p.2]
      exact h.mono p.2 hst
  · intro p
    induction p using d.induction_on
    · exact isClosed_eq (hc _) continuous_const
    · rename_i p
      rw [eq _ p.2,h.path_zero p.2]
  · intro p s t
    induction p using d.induction_on
    · exact isClosed_eq (hc _) ((hc _).add (hc _))
    · rename_i p
      rw [eq _ p.2,eq _ p.2,eq _ p.2,h.path_add p.2]
  · intro p t
    induction p using d.induction_on
    · exact isClosed_eq (Form.continuous_deg.comp (hc _))
        (Profile.continuous_mass.mul continuous_const)
    · rename_i p
      rw [eq _ p.2,h.deg p.2]
  · intro c p t
    induction p using d.induction_on
    · exact isClosed_eq ((hc _).comp (continuous_id.const_smul c)) (hc _)
    · rename_i p
      have hp : Continuous (c • p.val) := continuous_const.mul p.2
      rw [eq _ hp,eq _ p.2,h.scale p.2]
  · intro p q t
    induction p,q using d.induction_on₂
    · exact isClosed_eq ((hc _).comp (continuous_fst.add continuous_snd))
        (((hc _).comp continuous_fst).add ((hc _).comp continuous_snd))
    · rename_i p q
      have hp : Continuous (p.val + q.val) :=
        (show Continuous p.val from p.2).add q.2
      rw [eq _ hp,eq _ p.2,eq _ q.2,h.add p.2 q.2]
  · intro p q
    induction p,q using d.induction_on₂
    · simp only [lub_metric]
      have a := (hc (-1)).comp (continuous_fst (X := Profile G) (Y := Profile G))
      have b := (hc (-1)).comp (continuous_snd (X := Profile G) (Y := Profile G))
      have c := (hc (-1)).comp (continuous_fst.inf continuous_snd)
      exact (isClosed_le a c).and ((isClosed_le b c).and
        (isClosed_eq (a.edist b) ((a.edist c).add (b.edist c))))
    · rename_i p q
      have hp : Continuous (p.val ⊓ q.val) :=
        (show Continuous p.val from p.2).inf q.2
      rw [eq (p.val ⊓ q.val) hp,eq _ p.2,eq _ q.2]
      exact h.lub p.2 q.2

end Smooth
end Lines
end OAI.NumberTheory.Langlands.FundamentalCurve
