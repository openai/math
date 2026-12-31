module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanProd
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Edges

/-!
# Passing differences of calls to the limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


open MeasureTheory Filter Set Topology

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {m : Mean X} {n : Mean Y} {s : X → ℝ} {t : Y → ℝ}

/-- Payoff. -/
def put (a x : ℝ) := max (a-x) 0

theorem continuous_put {x y : X → ℝ} (cx : Continuous x) (cy : Continuous y) :
    Continuous (fun u => put (x u) (y u)) :=
  (cx.sub cy).max continuous_const

def PayEq (m : Mean X) (s : X → ℝ) (n : Mean Y) (t : Y → ℝ) : Prop :=
  ∀ a : ℝ, m.expect (fun x => put a (s x)) = n.expect (fun y => put a (t y))

variable [CompactSpace X] [CompactSpace Y]

theorem PayEq.mean (h : PayEq m s n t) (cs : Continuous s) (ct : Continuous t) :
    m.expect s = n.expect t := by
  obtain ⟨a,b⟩ := ((isCompact_range cs).union (isCompact_range ct)).bddAbove
  have e (x) : put a (s x) = a - s x := max_eq_left (sub_nonneg.mpr (b (.inl (mem_range_self x))))
  have d (y) : put a (t y) = a - t y := max_eq_left (sub_nonneg.mpr (b (.inr (mem_range_self y))))
  simpa only [e,d,Mean.expect_sub,Mean.expect_const,sub_right_inj] using h a

theorem PayEq.neg (h : PayEq m s n t) (cs : Continuous s) (ct : Continuous t) :
    PayEq m (fun x => -s x) n (fun y => -t y) := by
  intro a
  have e (x) : put a (-x) = put (-a) x + x + a := by unfold put; grind
  simp only [e,Mean.expect_add,Mean.expect_const,h (-a),h.mean cs ct]

variable {s' : X → ℝ} {t' : Y → ℝ}

-- Here each pair of laws is on one space (but means may differ).
theorem pair_pay [T2Space X] [T2Space Y]
    {m' : Mean X} {n' : Mean Y}
    (cs : Continuous s) (ct : Continuous t) (cs' : Continuous s') (ct' : Continuous t')
    (h : PayEq m s n t) (h' : PayEq m' s' n' t') (a : ℝ) :
    m.expect (fun x => m'.expect (fun y => put a (s x - s' y))) =
      n.expect (fun x => n'.expect (fun y => put a (t x - t' y))) := by
  have r x : m'.expect (fun y => put a (x-s' y)) = n'.expect (fun y => put a (x-t' y)) := by
    have e y : put a (x-y) = put (a-x) (-y) := by unfold put; rw [sub_sub_eq_add_sub]; congr 1; ring
    simp_rw [e]
    exact h'.neg cs' ct' _
  simp_rw [r]
  rw [Mean.swap, Mean.swap n n']
  · refine n'.congr fun y => ?_
    have e x : put a (x-t' y) = put (a+t' y) x := by unfold put; congr 1; ring
    simp_rw [e]; exact h _
  · exact continuous_put continuous_const ((ct.comp continuous_fst).sub (ct'.comp continuous_snd))
  exact continuous_put continuous_const ((cs.comp continuous_fst).sub (ct'.comp continuous_snd))

end

section

/-- Interval mean. -/
abbrev Im (M : ℝ) := Mean (Icc (0:ℝ) M)
variable {M : ℝ}

def Mimics (m : Im M) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∫ x, f x ∂μ) = m.expect (fun x => f x)

theorem mimic (hM : 0 ≤ M) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) M) : ∃ m : Im M, Mimics m μ := by
  let p := projIcc (0:ℝ) M hM
  have c : Continuous p := continuous_projIcc
  have i (f : C(Icc (0:ℝ) M, ℝ)) : Integrable (fun x => f (p x)) μ :=
    (integrable_const ‖f‖).mono' (f.continuous.comp c).aestronglyMeasurable
      (.of_forall fun _ => f.norm_coe_le_norm _)
  let m : Im M := {
    onC := fun f => ∫ x, f (p x) ∂μ
    addC := fun f g => integral_add (i f) (i g)
    smulC := fun a _ => integral_const_mul a _
    constC := fun _ => by simp
    nonnegC := fun _ g => integral_nonneg fun _ => g _ }
  refine ⟨m,fun f cf => ?_⟩
  refine Eq.trans ?_ (m.expect_coe ⟨_,cf.comp continuous_subtype_val⟩).symm
  refine integral_congr_ae (h.mono fun x hx => congrArg f ?_)
  exact (congrArg Subtype.val (projIcc_of_mem hM hx)).symm

/-- Product put. -/
def double (m n : Im M) (a : ℝ) :=
  m.expect fun x => n.expect fun y => put a (x-y : ℝ)

theorem Mimics.double_eq {m n : Im M} {μ ν : Measure ℝ} (h : Mimics m μ) (k : Mimics n ν)
    (a : ℝ) :
    (∫ x, ∫ y, put a (x-y) ∂ν ∂μ) = double m n a := by
  simp_rw [fun x => k (fun y => put a (x-y)) (continuous_put (continuous_const (y := a))
    ((continuous_const (y := x)).sub continuous_id))]
  apply h
  exact n.continuous_mean (continuous_put continuous_const
    (continuous_fst.sub (continuous_subtype_val.comp continuous_snd)))

theorem continuous_double (a) :
    Continuous (fun p : Im M × Im M => double p.1 p.2 a) := by
  apply Mean.continuous_expect₂ continuous_fst
  apply Mean.continuous_expect₂ (continuous_snd.comp continuous_fst)
  exact continuous_put continuous_const ((continuous_subtype_val.comp
    (continuous_snd.comp continuous_fst)).sub (continuous_subtype_val.comp continuous_snd))

theorem exists_lim {N} (u : Ultrafilter N) (m : N → Im M) :
    ∃ a, Tendsto m u (𝓝 a) := by
  obtain ⟨a,_,h⟩ := isCompact_univ.ultrafilter_le_nhds (u.map m) (by simp)
  exact ⟨a,h⟩

end
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
