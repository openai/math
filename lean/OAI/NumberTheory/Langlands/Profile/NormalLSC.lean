module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# LSC normalization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Filter Topology Set _root_.MeasureTheory TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

def CleanLSC (f g : Profile G) : Prop :=
  LowerSemicontinuous g ∧ g.toFun ≤ᵐ[kappa G] f.toFun ∧
  ∀ h : Profile G, LowerSemicontinuous h → h.toFun ≤ᵐ[kappa G] f.toFun → h ≤ g

theorem lsc_le_global {g : Profile G} {a : ℝ} {X : Set (TimeGroup G)}
    (lsc : LowerSemicontinuous g)
    (op : IsOpen X) (ae : ∀ᵐ x ∂(kappa G), x ∈ X → g x ≤ a) :
    ∀ x ∈ closure X, g x ≤ a := by
  have o := (lsc.isClosed_preimage a).isOpen_compl
  suffices X ∩ (g.toFun ⁻¹' Iic a)ᶜ = ∅ by
    intro x hx
    refine closure_minimal ?_ (lsc.isClosed_preimage a) hx
    intro y hy
    by_contra e
    exact (notMem_empty y) (this ▸ (show y ∈ X ∩ _ from ⟨hy,e⟩))
  apply (op.inter o).eq_empty_of_measure_zero (μ := kappa G)
  rw [← compl_mem_ae_iff]
  exact ae.mono fun _ hx h => h.2 (hx h.1)

variable [SecondCountableTopology G]

private theorem cleanLSC_exists (f : Profile G) : ∃ g, CleanLSC f g := by
  let D := {g : Profile G // LowerSemicontinuous g ∧ g.toFun ≤ᵐ[kappa G] f.toFun}
  let z : D := ⟨0,lowerSemicontinuous_const,ae_of_all _ f.nonneg⟩
  let : Nonempty D := ⟨z⟩
  obtain ⟨C,hC⟩ := f.bdd
  let g (x : TimeGroup G) := ⨆ d : D, d.val x
  have bd (d : D) (x) : d.val x ≤ C := lsc_le_global d.property.1 isOpen_univ
    (d.property.2.mono (fun y hy _ => hy.trans ((le_abs_self _).trans (hC y))))
    x (subset_closure trivial)
  have bdd (x) : BddAbove (range fun d : D => d.val x) :=
    ⟨C, by rintro _ ⟨d,rfl⟩; exact bd d x⟩
  have nn (x) : 0 ≤ g x := le_ciSup (bdd x) z
  let A (d : D) := {p : TimeGroup G × ℝ | d.val p.1 ≤ p.2}ᶜ
  have op (d : D) : IsOpen (A d) :=
    (lowerSemicontinuous_iff_isClosed_epigraph.mp d.property.1).isOpen_compl
  have eq : {p : TimeGroup G × ℝ | g p.1 ≤ p.2}ᶜ = ⋃ d, A d := by
    ext p
    simp only [mem_compl_iff, mem_ofPred_eq, A, mem_iUnion, g, ciSup_le_iff (bdd p.1), not_forall]
  have lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_epigraph, ← isOpen_compl_iff, eq]
    exact isOpen_iUnion op
  have ae : ∀ᵐ x ∂(kappa G), g x ≤ f x := by
    obtain ⟨r,hr,cov⟩ := (HereditarilyLindelofSpace.isLindelof _).elim_countable_subcover A op eq.subset
    have := hr.to_subtype
    have e : ∀ᵐ x ∂(kappa G), ∀ d : r, d.val.val x ≤ f x := ae_all_iff.mpr (fun d => d.val.property.2)
    filter_upwards [e] with x hx
    by_contra h
    obtain ⟨d,h⟩ := mem_iUnion.mp (cov (a := (x,f x)) h)
    obtain ⟨hd,k⟩ := mem_iUnion.mp h
    exact k (hx ⟨d,hd⟩)
  have supp : Function.support g ⊆ tsupport f.toFun := by
    intro x hx
    by_contra xt
    have o : IsOpen ({x | g x ≤ 0}ᶜ ∩ (tsupport f.toFun)ᶜ) :=
      (lsc.isClosed_preimage 0).isOpen_compl.inter (isClosed_tsupport _).isOpen_compl
    apply o.measure_ne_zero (kappa G) ⟨x, not_le.mpr ((nn x).lt_of_ne (Ne.symm hx)), xt⟩
    rw [← compl_mem_ae_iff]
    exact ae.mono fun _ hy h => h.1 (hy.trans (image_eq_zero_of_notMem_tsupport h.2).le)
  have norm (x) : ‖g x‖ ≤ C := by
    rw [Real.norm_of_nonneg (nn x)]
    exact ciSup_le fun d => bd d x
  exact ⟨⟨g,⟨lsc.measurable,
    .of_support_subset_isCompact f.hasCompactSupport supp,C,norm⟩,nn⟩,
    lsc,ae,fun d dl da x => le_ciSup (bdd x) (⟨d,dl,da⟩ : D)⟩

/-- The maximal lsc profile bounded above a.e. by the given one.
In particular a canonical lsc representative if one exists. -/
@[no_expose]
def polish (f : Profile G) : Profile G := (cleanLSC_exists f).choose

theorem polish_spec (f : Profile G) : CleanLSC f f.polish := (cleanLSC_exists f).choose_spec

theorem polish_mono {f g : Profile G} (h : f.toFun ≤ᵐ[kappa G] g.toFun) : f.polish ≤ g.polish :=
  g.polish_spec.2.2 _ f.polish_spec.1 (f.polish_spec.2.1.trans h)

theorem polish_congr {f g : Profile G} (h : f.toFun =ᵐ[kappa G] g.toFun) : f.polish = g.polish :=
  le_antisymm (polish_mono h.le) (polish_mono h.symm.le)

theorem polish_ae {f g : Profile G} (hg : LowerSemicontinuous g)
    (h : f.toFun =ᵐ[kappa G] g.toFun) : f.polish.toFun =ᵐ[kappa G] f.toFun := by
  have lo := f.polish_spec.2.2 _ hg h.symm.le
  filter_upwards [h, f.polish_spec.2.1] with x e u
  exact le_antisymm u (e.le.trans (lo x))

private theorem polish_le (f : Profile G) (z) :
    f.polish.right z ≤ (f.right z).polish :=
  (f.right z).polish_spec.2.2 _
    (f.polish_spec.1.comp (continuous_id.mul continuous_const))
    ((measurePreserving_mul_right _ z⁻¹).quasiMeasurePreserving.ae f.polish_spec.2.1)

theorem polish_right (f : Profile G) (z) : (f.right z).polish = f.polish.right z := by
  refine le_antisymm ?_ (polish_le _ _)
  simpa using right_mono z ((f.right z).polish_le z⁻¹)

open ArithmeticIntersections

variable {L : ℝ} {R : Arith} {P : PrimePlaces R} {t : Tape P L}

theorem polish_box {f : Profile G} {B : Box L} (h : f.toFun ≤ᵐ[kappa G] B.profile.toFun) :
    f.polish ≤ B.profile := by
  classical
  have s := f.polish_spec.1
  have a := f.polish_spec.2.1.trans h
  have b : ∀ᵐ x ∂kappa G, x.1.toAdd ∉ B.band.region → f.polish x ≤ 0 := by
    filter_upwards [a] with x e hx
    simpa [B.profile_apply, hx] using e
  intro x
  rw [B.profile_apply]
  split
  · refine lsc_le_global s isOpen_univ ?_ x (subset_closure trivial)
    filter_upwards [a] with y e
    rw [B.profile_apply] at e
    exact fun _ => e.trans (by split; exact le_rfl; exact B.pos.le)
  rename_i h
  suffices ∃ X : Set (TimeGroup G), IsOpen X ∧ x ∈ closure X ∧
      ∀ y ∈ X, y.1.toAdd ∉ B.band.region by
    obtain ⟨X,o,hx,h⟩ := this
    exact lsc_le_global s o (b.mono fun y hy e => hy (h y e)) x hx
  let p (x : TimeGroup G) := x.1.toAdd
  have c : Continuous p := by unfold p; fun_prop
  by_cases u : B.band.hi < p x
  · exact ⟨_, isOpen_lt continuous_const c, subset_closure u,
      fun _ v k => not_lt_of_ge k.2 v⟩
  have le : p x ≤ B.band.lo := le_of_not_gt fun e => h ⟨e,not_lt.mp u⟩
  refine ⟨p ⁻¹' Iio B.band.lo, isOpen_Iio.preimage c, ?_,
    fun _ v k => not_lt_of_ge k.1.le v⟩
  let i (u : ℝ) : TimeGroup G := (.ofAdd u,x.2)
  have ci : Continuous i := by unfold i; fun_prop
  have e : p x ∈ closure (Iio B.band.lo) := by rwa [closure_Iio]
  exact closure_minimal (by intro y hy; exact subset_closure hy) (isClosed_closure.preimage ci) e

omit [SecondCountableTopology G] in
theorem chart_ae {f g : Profile G} (h : f.toFun =ᵐ[kappa G] g.toFun) (l : t.Label G) :
    f.mass = g.mass ∧ f.moment = g.moment ∧
    (∀ B w, l.slotK B w f = l.slotK B w g) ∧
    (∀ w, l.kernel w f = l.kernel w g) ∧ (l.Regular f ↔ l.Regular g) := by
  have sub (p : Profile G) : (p-f).mass = (p-g).mass := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [sub_apply, sub_apply, hx]
  have sk (B w) : l.slotK B w f = l.slotK B w g := by
    unfold Tape.Label.slotK
    congr 1
    funext X
    simp only [Tape.Label.candidate,sub]
  refine ⟨integral_congr_ae h,integral_congr_ae ?_,sk,
    fun w => by simp only [Tape.Label.kernel,sk], by simp only [Tape.Label.Regular,sk]⟩
  filter_upwards [h] with x hx
  simp only [hx]

end OAI.NumberTheory.Langlands.Profile
