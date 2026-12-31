module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe.Assay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.CurveUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Probed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Native
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOrders

/-! # Stage pose depths, unary assay -/

@[expose] public section
noncomputable section

/-! ### Probe -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place

variable {I T : Type} {a : I → T}

theorem splice {l r : Place a a} (d : ∀ i j, l i ≠ r j) (z : Place a a) :
    ∃ p, p * l = l * z ∧ p * r = r := by
  classical
  let f i := if h : i ∈ Set.range l then l (z h.choose) else i
  have e (i) : f (l i) = l (z i) := by
    have h : l i ∈ Set.range l := ⟨_,rfl⟩
    rw [show f _ = _ from dite_eq_left h, l.injective h.choose_spec]
  have k (i) (h : i ∉ Set.range l) : f i = i := dite_eq_right h
  have inj : Function.Injective f := by
    intro i j h
    by_cases hi : i ∈ Set.range l <;> by_cases hj : j ∈ Set.range l
    · obtain ⟨_,rfl⟩ := hi
      obtain ⟨_,rfl⟩ := hj
      rw [e,e] at h
      rw [z.injective (l.injective h)]
    · obtain ⟨_,rfl⟩ := hi
      rw [e,k _ hj] at h
      exact (hj ⟨_,h⟩).elim
    · obtain ⟨_,rfl⟩ := hj
      rw [e,k _ hi] at h
      exact (hi ⟨_,h.symm⟩).elim
    · rwa [k _ hi,k _ hj] at h
  have label (i) : a (f i) = a i := by
    by_cases hi : i ∈ Set.range l
    · obtain ⟨_,rfl⟩ := hi
      rw [e,l.label,z.label,l.label]
    · rw [k _ hi]
  refine ⟨⟨⟨f,inj⟩,label⟩, Place.ext e, Place.ext fun i => k _ ?_⟩
  rintro ⟨_,h⟩
  exact d _ _ h

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Sites

variable {W k : Type} [Field k] {P : Pool W}
variable {M : Type} {m : M → Model k P} (B : Stage m)
variable {G : Ground} {A : Arena G} (i : M) (s : Scores A (m i).R)

abbrev rowHom (l : B.Rows) : B.Chart →+* B.Chart := (B.rowMap l).toRingHom

theorem splices {l r : B.Rows} (d : ∀ i j, l i ≠ r j) :
    DepthProbe.Splices (B.rowHom l) (B.rowHom r) := by
  intro s hs
  obtain ⟨z,rfl⟩ : s ∈ Set.range B.rowHom := hs.elim (fun h => ⟨_,h.symm⟩) (fun h => ⟨_,h.symm⟩)
  obtain ⟨p,e,k⟩ := Place.splice d z
  exact ⟨B.rowHom p, fun f => (B.rowMap_mul p l f).symm.trans
    (by rw [e]; exact B.rowMap_mul ..), fun f => (B.rowMap_mul p r f).symm.trans
    (by rw [k]; rfl)⟩

/-- Pose depth. -/
def probe : DepthProbe G.Pt B.Chart where
  ν x f := s.depth (A.inc x) (B.read i f)

variable [s.Play (m i)] (h : ∀ f, s.Strict (B.read i f))
include h

theorem probe_law : (B.probe i s).Law where
  nonneg _ f := (h f).ok _
  zero x := by simp only [probe,map_zero,s.depth_zero]
  add _ _ _ := by
    simp only [probe,map_add]
    exact s.depth_add _ (h _).rat (h _).rat
  mul _ _ _ := by
    simp only [probe,map_mul]
    exact s.mul.depth _ (h _).rat (h _).rat

theorem probe_row (l : B.Rows) (x f) :
    (B.probe i s).ν x (B.rowMap l f) = (B.probe i s).ν x f :=
  (s.pres_move _).depth _ (h _).rat

theorem probe_copies {l r : B.Rows} (d : ∀ i j, l i ≠ r j) :
    (B.probe i s).Copies (B.rowHom l) (B.rowHom r) where
  preserved := B.probe_row i s h l
  exact_add x f g := by
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (B.probe_row i s h l x f) (B.probe_row i s h r x g))
    simp only [probe,map_mul]
    obtain ⟨_,i₁⟩ := (m i).cover (B.read i f)
    obtain ⟨_,i₂⟩ := (m i).cover (B.read i g)
    have hl := h (B.rowMap l f)
    have hr := h (B.rowMap r g)
    refine (s.tensorPair ((m i).move_mem (B.rowMove l) i₁)
      ((m i).move_mem (B.rowMove r) i₂) ?_).depth _ hl.rat hr.rat
        (EReal.bot_lt_zero.trans_le (hl.ok _)).ne' (EReal.bot_lt_zero.trans_le (hr.ok _)).ne'
    rw [Finset.disjoint_left]
    intro j hj hk
    obtain ⟨_,_,p⟩ := Finset.mem_map.mp hj
    obtain ⟨_,_,q⟩ := Finset.mem_map.mp hk
    exact d _ _ (p.trans q.symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

/-! ### UnaryOrders -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Sites

variable {W k : Type} [Field k] {P : Pool W}
variable {M : Type} {m : M → Model k P} (B : Stage m)
variable {G : Ground} {A : Arena G} (i : M) (s : Scores A (m i).R)

namespace Localizes

variable {B i s} [s.Play (m i)] [G.Top] (l : B.Localizes i s)
include l

theorem reads : (B.probe i s).Reads (B.unaryIdeal i s) where
  toLaw := B.probe_law i s l.strict
  mem := l.mem_unaryIdeal
  tight := l.depth_inf
  outside {a x} hx := by
    obtain ⟨_,U,e,k,f,hf⟩ := l.gate_avoid a isClosed_singleton.isOpen_compl
      (Set.subset_compl_singleton_iff.mpr hx)
    have nx : x ∉ U.carrier := fun n => k n rfl
    exact ⟨_,pass_mem (hf.pass e),(l.gate_upper hf x).trans
      (by rw [Pattern.of_notMem nx,EReal.coe_zero])⟩

theorem assay {p q : B.Rows} (d : ∀ i j, p i ≠ q j) :
    (B.probe i s).Assay (B.unaryIdeal i s) (B.rowHom p) (B.rowHom q) where
  toReads := l.reads
  toCopies := B.probe_copies i s l.strict d
  splices := B.splices d
  factors := DepthProbe.factors_of_usc fun f => Scores.upperSemicontinuous_depth (l.strict f)

theorem umarks_on (a) :
    ((B.umarks i s).ord a).on B.origin = B.unaryIdeal i s a :=
  B.stackEq_origin _ (fun r => l.rowMap_unaryIdeal r a)

theorem umarks_chart : (B.umarks i s).Chart B.origin where
  reach X := ⟨Record.Chart.toChart X⟩
  regular a := by
    rw [l.umarks_on]
    obtain ⟨_,e⟩ := a.exists_envelope
    obtain ⟨_,h,r,_⟩ := l.sandwich e
    exact ⟨_,h,r⟩

theorem native : Marks.Native (B.unaryIdeal i s) where
  zero := B.unaryIdeal_zero ..
  anti := B.unaryIdeal_anti _ _
  add := l.unaryIdeal_add
  envelope := l.exists_envelope_mem
  sandwich e := by
    obtain ⟨_,h,_,k⟩ := l.sandwich e
    exact ⟨_,h,fun _ hx => Ideal.mem_span_singleton.mp (k hx)⟩

theorem umarks_fracs : (B.umarks i s).Fracs := by
  apply l.umarks_chart.fracs
  apply l.umarks_chart.law
  rw [funext l.umarks_on]
  exact l.native

theorem umarks_probed : (B.umarks i s).Probed B.origin (B.probe i s) := by
  obtain ⟨p,q,d⟩ := B.disjoint_columns
  refine ⟨B.recordChart.step p,B.recordChart.step q,?_⟩
  rw [funext l.umarks_on, B.recordChart.base_step,B.recordChart.base_step]
  exact l.assay d

end Localizes
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
