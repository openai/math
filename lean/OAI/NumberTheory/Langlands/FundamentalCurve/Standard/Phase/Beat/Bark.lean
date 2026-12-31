module

public import OAI.Analysis.Langlands.Energy.BoxLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# A family of calendar bars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open Set _root_.MeasureTheory TimeGroup ArithmeticIntersections

structure Beat where
  t : ℝ
  pos : 0 < t
  short : t ≤ 1
  small : t < Real.log 2

namespace Beat

open Analysis.Langlands MeasureTheory.Langlands

variable (b : Beat)

/-- Cell profile in a short time interval. -/
def bark {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    (e : Set G) : Profile G :=
  open Classical in
  if h : MeasurableSet e then .bar 0 b.t h 1 else 0

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] {e d : Set G}

lemma coe (h : MeasurableSet e) :
    (b.bark e).toFun = (rect 0 b.t e).indicator (fun _ => 1) := by
  rw [bark,dite_eq_left h,Profile.coe_bar,max_eq_left zero_le_one]

lemma support (h : MeasurableSet e) :
    Function.support (b.bark e) = rect 0 b.t e := by simp [b.coe h]; exact fun _ _ => one_ne_zero

lemma disjoint (h : MeasurableSet e) :
    Disjoint (Function.support (b.bark e)) (Function.support (b.bark eᶜ)) := by
  rw [b.support h,b.support h.compl]
  exact Set.disjoint_left.mpr fun _ x y => y.2 x.2

lemma one (h : MeasurableSet e) {z} (p : b.bark e z ≠ 0) :
    z.1.toAdd ∈ Ioc 0 b.t ∧ z.2 ∈ e ∧ b.bark e z = 1 :=
  have k : z ∈ rect 0 b.t e := b.support h ▸ p
  ⟨k.1,k.2,by rw [b.coe h,indicator_of_mem k]⟩
lemma mono (h : MeasurableSet e) (k : MeasurableSet d) (l : e ⊆ d) :
    b.bark e ≤ b.bark d := by
  intro z
  rw [b.coe h,b.coe k]
  exact indicator_le_indicator_of_subset
    (prod_mono_right l) (fun _ => zero_le_one) z

def box {L} (l : b.t ≤ L) : Box L :=
  ⟨⟨0,b.t,b.pos,by simpa⟩,1,zero_lt_one⟩

lemma profile {L} (l : b.t ≤ L) : ((b.box l).profile : Profile G) = b.bark univ := by
  rw [bark,dite_eq_left MeasurableSet.univ]; rfl

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]

lemma mass (h : MeasurableSet e) :
    (b.bark e).mass = b.t * (haarProb G).real e := by
  rw [bark,dite_eq_left h,Profile.mass_bar]
  simp [b.pos.le]

lemma whole : (b.bark (G := G) univ).mass = b.t := by simp [b.mass MeasurableSet.univ]

lemma mass_le (h : MeasurableSet e) : (b.bark e).mass ≤ 1 := by
  have p := Profile.mass_le_mass (b.mono h .univ (subset_univ _))
  rw [whole] at p
  exact p.trans b.short

lemma mass_pair (h : MeasurableSet e) :
    (b.bark e).mass + (b.bark eᶜ).mass = b.t := by
  rw [mass _ h,mass _ h.compl,← mul_add,measureReal_add_measureReal_compl h]
  simp
lemma moment (h : MeasurableSet e) : (b.bark e).moment ≤ 2 * (b.bark e).mass := by
  rw [Profile.moment_eq_mass_weight]
  unfold Profile.mass
  rw [← integral_const_mul]
  apply integral_mono (Profile.integrable _) ((Profile.integrable _).const_mul _)
  intro z
  simp only [Profile.weight_apply,one_mul]
  by_cases k : b.bark e z = 0
  · rw [k]; simp
  apply mul_le_mul_of_nonneg_right _ ((b.bark e).nonneg _)
  exact (Real.exp_le_exp.mpr ((b.one h k).1.2.trans b.small.le)).trans_eq
    (Real.exp_log (by norm_num))

lemma lsc (h : MeasurableSet e) (k : (b.bark e).Jordan) :
    ∃ g : Profile G, dist (b.bark e) g = 0 ∧ LowerSemicontinuous g.toFun := by
  let s := interior (rect 0 b.t e)
  have c : IsCompact (closure s) :=
    isCompact_closure_rect.closure_of_subset (interior_subset.trans subset_closure)
  refine ⟨Profile.strip isOpen_interior.measurableSet c 1,
    (Profile.dist_eq_zero_iff ..).mpr ?_, isOpen_interior.lowerSemicontinuous_indicator zero_le_one⟩
  filter_upwards [k] with z f
  change b.bark e z = s.indicator (fun _ => 1) z
  by_cases p : b.bark e z ≠ 0
  · have y : z ∈ s := mem_interior_iff_mem_nhds.mpr <|
      b.support h ▸ (f.eventually_ne p)
    rw [indicator_of_mem y,(b.one h p).2.2]
  · have y : z ∉ s := fun t => p (show z ∈ Function.support (b.bark e) from b.support h ▸ interior_subset t)
    rw [indicator_of_notMem y]
    exact not_ne_iff.mp p

lemma right (h : MeasurableSet e) (k : G) :
    (b.bark e).right (1,k) = b.bark ((· * k⁻¹) ⁻¹' e) := by
  have q := h.preimage (continuous_mul_const k⁻¹).measurable
  ext z
  rw [Profile.right_apply,b.coe h,b.coe q]
  have k' : z * (1,k)⁻¹ ∈ rect 0 b.t e ↔ z ∈ rect 0 b.t ((· * k⁻¹) ⁻¹' e) := by
    change ((z.1 * 1⁻¹).toAdd ∈ Ioc 0 b.t ∧ z.2 * k⁻¹ ∈ e) ↔ _
    rw [inv_one,mul_one]; rfl
  by_cases l : z * (1,k)⁻¹ ∈ rect 0 b.t e
  · rw [indicator_of_mem l,indicator_of_mem (k'.mp l)]
  · rw [indicator_of_notMem l,indicator_of_notMem (k'.not.mp l)]

omit [IsTopologicalGroup G] [BorelSpace G] in
lemma isBox (h : MeasurableSet e) :
    Energy.IsBox (.id _) 0 b.t 1 e (b.bark e) where
  le z := by
    by_cases k : b.bark e z = 0
    · simp [k]
    · exact (b.one h k).2.2.le
  eq z l u := by
    rw [zero_add] at l
    rw [b.coe h,indicator_of_mem (show z ∈ rect 0 b.t e from ⟨⟨l.1,l.2.le⟩,u⟩)]
  support z k := by
    obtain ⟨⟨x,y⟩,p,_⟩ := b.one h k
    rw [zero_add]; exact ⟨⟨x.le,y⟩,p⟩

end Beat
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
