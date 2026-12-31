module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Score
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mirror

/-!
# Mode cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace

variable {L : Lab}


namespace Score

def pack (f : Beat → Frame L)
    (hf : IsSignal (fun p : TimeGroup L.G => f p.1 p.2)) : Score L :=
  Reading.mk _ hf fun _ _ h => by rw [h.1]; exact Reading.same _ h.2

def stack (F : Score L) (g : Beat → Frame L)
    (hg : Measurable (fun p : TimeGroup L.G => g p.1 p.2))
    (hb : ∃ C, ∀ x a, ‖g x a‖ ≤ C) : Score L :=
  pack (fun x => slice x F * g x) (by
    obtain ⟨C,hC⟩ := hb
    obtain ⟨u,hu,hu0,he⟩ := shadow F.signal continuous_fst
    refine signal_le (g := fun p => C * u p.1) ?_ ?_ ?_
    · simp only [Frame.coe_mul, fuse,mulConv_apply,slice_apply]
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      apply Measurable.stronglyMeasurable
      exact (F.measurable.comp (f := fun p : TimeGroup L.G × L.G => (p.1.1,p.2)) (by fun_prop)).mul
        (hg.comp (f := fun p : TimeGroup L.G × L.G => (p.1.1,p.2⁻¹*p.1.2)) (by fun_prop))
    · exact (widen hu).const_smul C
    · intro p
      refine (Frame.norm_apply_mul ..).trans ?_
      rw [mul_comm C]
      exact mul_le_mul (Frame.norm_le _ (fun a => he (p.1,a)))
        (Frame.norm_le _ (hC _)) (norm_nonneg _) (hu0 _))

private def duo (F G : Score L) (x : Beat) : Score L :=
  stack F (fun y => slice (y⁻¹*x) G)
    (G.measurable.comp (f := fun p : TimeGroup L.G => (p.1⁻¹*x,p.2)) (by fun_prop))
    (G.signal.bdd.imp fun _ h y a => h (_,a))

private lemma slice_duo (F G : Score L) (x y) :
    slice y (duo F G x) = slice y F * slice (y⁻¹*x) G := rfl

private lemma slice_total_duo (F G : Score L) (x) :
    slice x (F * G) = total (duo F G x) := DFunLike.ext _ _ (slice_mul F G x)

end Score

namespace Mode

open MeasureTheory.Langlands

def cut (i : Mode L) : Score L →ₗ[ℂ] Score L where
  toFun F := stack F (fun _ => i.e) (i.e.measurable.comp measurable_snd)
    ⟨_, fun _ => i.norm_e⟩
  map_add' F G := slice_ext _ _ (fun x => by
    change slice x (F+G) * i.e = slice x F * i.e + slice x G * i.e
    rw [map_add, add_mul])
  map_smul' c F := slice_ext _ _ (fun x => by
    change slice x (c • F) * i.e = c • (slice x F * i.e)
    rw [map_smul, smul_mul_assoc])

variable (i : Mode L) (F G : Score L)

lemma slice_cut (x) : slice x (i.cut F) = i.facet (slice x F) := rfl

lemma cut_apply (x a) :
    i.cut F (x,a) = ∫ b, F (x,b) * i.e (b⁻¹ * a) ∂haarProb L.G := rfl

lemma total_cut : total (i.cut F) = i.facet (total F) := by
  ext a
  rw [facet_def, Frame.coe_mul,fuse,mulConv_apply,total_apply]
  simp_rw [cut_apply, total_apply]
  rw [integral_integral_swap]
  · simp_rw [integral_mul_const]
  · exact (F.signal.mul_continuous (g := fun p => i.e (p.2⁻¹ * a))
      (i.continuous_e.comp (by fun_prop))).integrable (μ := kappa L.G)

lemma cut_twist (z) : i.cut (twist z F) = twist z (i.cut F) :=
  slice_ext _ _ fun x => by simp [slice_cut,slice_twist]

lemma cut_shift (s) : i.cut (shift s F) = shift s (i.cut F) :=
  slice_ext _ _ fun x => by simp [slice_cut,slice_shift]

lemma hat_cut (t) : hatAt t (i.cut F) = i.facet (hatAt t F) := by
  simp [hatAt,← cut_twist,total_cut]

lemma cut_left : i.cut (F * G) = i.cut F * G := by
  apply slice_ext; intro x
  rw [slice_cut, slice_total_duo,slice_total_duo,← total_cut]
  congr 1
  apply slice_ext; intro y
  rw [slice_cut,slice_duo,slice_duo,slice_cut,facet_left]

lemma cut_right : i.cut (F * G) = F * i.cut G := by
  apply slice_ext; intro x
  rw [slice_cut, slice_total_duo,slice_total_duo,← total_cut]
  congr 1
  apply slice_ext; intro y
  rw [slice_cut,slice_duo,slice_duo,slice_cut,facet_right]

@[simp] lemma cut_cut : i.cut (i.cut F) = i.cut F := by
  apply slice_ext; intro; simp [slice_cut]

lemma cut_ne {j} (h : i ≠ j) : i.cut (j.cut F) = 0 := by
  apply slice_ext; intro; simp [slice_cut,i.facet_ne h]

lemma cut_star : i.twin.cut (star F) = star (i.cut F) := by
  apply slice_ext; intro x
  change i.twin.facet (star (slice x F)) = star (i.facet (slice x F))
  rw [i.twin_facet]

end Mode

abbrev Pulse := Reading (Eq (α := ℝ))

lemma bounds_mul {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {f g : X → ℂ} (hf : IsSignal f) (hg : Measurable g)
    (h : ∃ C, ∀ x, ‖g x‖ ≤ C) : IsSignal (f * g) := by
  obtain ⟨C,hC⟩ := h
  apply signal_le (hf.measurable.mul hg) (hf.norm.const_smul C)
  intro x
  simpa [mul_comm C] using mul_le_mul_of_nonneg_left (hC x) (norm_nonneg (f x))

def chord (h : Pulse) (f : Frame L) : Score L :=
  pack (fun x => h x.toAdd • f)
    (bounds_mul (widen (X := Beat) h.signal) (f.measurable.comp measurable_snd)
      (f.signal.bdd.imp fun _ h p => h p.2))

variable (h : Pulse) (f : Frame L)

lemma chord_apply (p) : chord h f p = h p.1.toAdd * f p.2 := rfl
lemma chord_slice (x) : slice x (chord h f) = h x.toAdd • f := rfl

lemma Mode.cut_chord (i : Mode L) : i.cut (chord h f) = chord h (i.facet f) :=
  slice_ext _ _ fun x => by simp [Mode.slice_cut,chord_slice]

lemma chord_laplace (z) : total (twist z (chord h f)) = laplace h z • f := by
  ext a
  simp only [total_apply, twist_apply,chord_apply, ← mul_assoc,integral_mul_const]
  rfl

lemma chord_hat (t) : hatAt t (chord h f) = angFT h t • f := chord_laplace ..

lemma chord_total : total (chord h f) = (∫ x, h x) • f := by
  ext a
  simp only [total_apply,chord_apply, integral_mul_const]
  rfl

lemma chord_star : star (chord h f) = chord (star h) (star f) := by ext; simp [chord_apply]

def Pulse.mk (h : ℝ → ℂ) (hs : IsSignal h) : Pulse :=
  Reading.mk h hs (fun _ _ => congrArg _)

@[simp] lemma Pulse.coe_mk (h : ℝ → ℂ) (hs : IsSignal h) : ⇑(Pulse.mk h hs) = h := rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
