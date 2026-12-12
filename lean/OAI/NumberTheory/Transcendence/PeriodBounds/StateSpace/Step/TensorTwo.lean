module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Lift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientDigitBand
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient

/-!
# Tensor and reindex
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Two

variable [CoreFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma ext_rho {x y : StateSpace A t ι} (h : ∀ n, x.rho n = y.rho n) : x = y := by
  exact ext (tendsto_nhds_unique (tendsto_rho x) ((tendsto_rho y).congr
    (fun n => by rw [h])))

lemma ext_restrict {x y : StateSpace A t ι} (h : ∀ B, x.restrict B = y.restrict B) : x = y := by
  exact ext_rho fun _ => h _

lemma thin [IsEmpty ι] : Subsingleton (StateSpace A t ι) := by
  exact ⟨fun _ _ => ext_rho fun _ => Subsingleton.elim ..⟩

end Two

theorem ExtLaw.of_prerequisites [CoreFacts] : ExtLaw where
  ext_rho := Two.ext_rho
  ext_restrict := Two.ext_restrict
  thin := Two.thin

namespace Two
variable [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

section Reindex
omit [CoreFacts] in
lemma rel_close (e : ι ≃ κ) {x : AmbientSpace A t ι} {a S} (h : x.Close a S) :
    (x.reindex e).Close a S := by
  intro n hn
  obtain ⟨y,c,d⟩ := h n hn
  refine ⟨run ((radial n).relabel e).toEquiv (show A (Labels ((radial n).pull e)) from y),
    c.run ((radial n).relabel e),?_⟩
  rw [AmbientSpace.embed_relabel, (AmbientSpace.isometry_reindex e).dist_eq]
  exact d

lemma val_reindex (e : ι ≃ κ) (x : StateSpace A t ι) : (x.reindex e).val = x.val.reindex e := by
  exact val_map ((AmbientSpace.isometry_reindex e).continuous.comp isometry_val.continuous)
    (fun _ ⟨a,h⟩ => ⟨a,rel_close e h⟩) x

lemma close_reindex {a : Bond} {S : ℝ} {x : StateSpace A t ι} (h : x.Close a S) (e : ι ≃ κ) :
    (x.reindex e).Close a S := by
  rw [Close, val_reindex]; exact rel_close e h

lemma localized_reindex {x : StateSpace A t ι} (h : x.Localized) (e : ι ≃ κ) :
    (x.reindex e).Localized := by
  exact h.imp fun _ h => close_reindex h e

lemma restrict_reindex (e : ι ≃ κ) (x : StateSpace A t ι) (B : DigitBand κ) :
    (x.reindex e).restrict B = run (B.relabel e).toEquiv (x.restrict (B.pull e)) := by
  rw [restrict, val_reindex]; exact AmbientSpace.restrict_reindex e (lives x) _

lemma rho_reindex (e : ι ≃ κ) (x : StateSpace A t ι) (n : ℕ) :
    (x.reindex e).rho n = run ((radial n).relabel e).toEquiv (x.rho n) := by
  exact restrict_reindex e x _

lemma length_reindex (e : ι ≃ κ) (x : StateSpace A t ι) : (x.reindex e).length = x.length := by
  rw [length, length, AmbientSpace.length, AmbientSpace.length]
  change limUnder atTop (fun n => (radial n).len t ((x.reindex e).rho n)) = _
  refine congrArg (limUnder atTop) (funext fun n => ?_)
  rw [rho_reindex]; exact DigitBand.len_relabel (B := radial n) e t _

lemma isometry_reindex (e : ι ≃ κ) : Isometry (reindex e : StateSpace A t ι → _) := by
  exact Isometry.of_dist_eq fun x y => by
    rw [← dist_val, val_reindex, val_reindex, (AmbientSpace.isometry_reindex e).dist_eq, dist_val]

lemma wMap_reindex (e : ι ≃ κ) : WMap (reindex e : StateSpace A t ι → _) := by
  apply wMap_of_val
  rw [show val ∘ (reindex e : StateSpace A t ι → _) = AmbientSpace.reindex e ∘ val
    from funext (val_reindex e)]
  exact (AmbientSpace.wMap_reindex e).comp wMap_val

omit [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [A.FlagInterpolation] [A.Fold] in
lemma rel_splits {B L H : DigitBand κ} (p : B.Parts L H) (e : ι ≃ κ)
    {s : Tail} {x : A (Labels (B.pull e))} {δ}
    (h : (p.pull e).Splits t s x δ) :
    p.Splits t s (run (B.relabel e).toEquiv x) δ := by
  cases s
  · obtain ⟨y,d⟩ := h
    refine ⟨run (H.relabel e).toEquiv y, ?_⟩
    rw [← A.run_anchor (L.relabel e).toEquiv, ← p.relabel_splice, dist_run]
    exact d
  · obtain ⟨y,d⟩ := h
    refine ⟨run (L.relabel e).toEquiv y, ?_⟩
    rw [← A.run_anchor (H.relabel e).toEquiv, ← p.relabel_splice, dist_run]
    exact d

lemma tails_reindex {a : Bond} {s : Tail} {j : ℤ} {x : StateSpace A t ι}
      (h : x.Tails a s j) (e : ι ≃ κ) : (x.reindex e).Tails a s j := by
  intro B i hi
  rw [restrict_reindex]
  exact rel_splits _ e (h _ i hi)

end Reindex

omit [CoreFacts] in
lemma joint_close {x : AmbientSpace A t ι} {y : AmbientSpace A t κ} {a b S}
    (hx : x.Close a S) (hy : y.Close b S) :
    (x.tensor y).Close (a+b) S := by
  intro n hn
  obtain ⟨v,c,d⟩ := hx n (Bond.ready_add.mp hn).1
  obtain ⟨w,C,D⟩ := hy n (Bond.ready_add.mp hn).2
  refine ⟨(radial n).stitch v w, (c.pack C).run (radial n).divide.symm, ?_⟩
  erw [AmbientSpace.embed_stitch]
  refine le_trans ?_ ((add_le_add d D).trans (Bond.fee_add ..))
  rw [← sq_le_sq₀ dist_nonneg (by positivity), AmbientSpace.sq_tensor]
  change dist x (AmbientSpace.embed t v) ^ 2 + dist y (AmbientSpace.embed t w) ^ 2 ≤ _
  rw [add_sq]
  gcongr; exact le_add_of_nonneg_right (by positivity)

lemma val_tensor (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).val = x.val.tensor y.val := by
  exact val_map₂ (f := fun p => p.1.val.tensor p.2.val)
    (AmbientSpace.wMap_tensor.continuous.comp
      ((isometry_val.continuous.comp continuous_fst).prodMk
      (isometry_val.continuous.comp continuous_snd)))
    (fun _ _ ⟨_,h⟩ ⟨_,k⟩ => ⟨_,joint_close h k⟩) x y

lemma close_tensor {a b : Bond} {S : ℝ} {x : StateSpace A t ι} {y : StateSpace A t κ}
      (hx : x.Close a S) (hy : y.Close b S) : (x.tensor y).Close (a + b) S := by
  rw [Close, val_tensor]; exact joint_close hx hy

lemma localized_tensor {x : StateSpace A t ι} {y : StateSpace A t κ} (hx : x.Localized) (hy : y.Localized) :
    (x.tensor y).Localized := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,k⟩ := hy
  exact ⟨_,close_tensor h k⟩

lemma restrict_tensor (x : StateSpace A t ι) (y : StateSpace A t κ) (B : DigitBand (ι ⊕ κ)) :
    (x.tensor y).restrict B = B.stitch (x.restrict _) (y.restrict _) := by
  rw [restrict, val_tensor]; exact AmbientSpace.restrict_tensor (lives x) (lives y) B

lemma rho_tensor (x : StateSpace A t ι) (y : StateSpace A t κ) (n : ℕ) :
    (x.tensor y).rho n = (radial n).stitch (x.rho n) (y.rho n) := by
  exact restrict_tensor x y _

lemma length_tensor {x : StateSpace A t ι} {y : StateSpace A t κ} (hx : x.Localized) (hy : y.Localized) :
    (x.tensor y).length = x.length + y.length := by
  exact tendsto_nhds_unique (tendsto_length (localized_tensor hx hy))
    (((tendsto_length hx).add (tendsto_length hy)).congr fun n => by
      rw [rho_tensor]; exact ((radial n).len_stitch t (x.rho n) (y.rho n)).symm)

lemma sq_tensor (x x' : StateSpace A t ι) (y y' : StateSpace A t κ) :
    dist (x.tensor y) (x'.tensor y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [← dist_val, val_tensor, val_tensor, AmbientSpace.sq_tensor, dist_val, dist_val]

lemma chord_tensor (x x' : StateSpace A t ι) (y y' : StateSpace A t κ) (s : I) :
    chord (x.tensor y) (x'.tensor y') s = (chord x x' s).tensor (chord y y' s) := by
  have := s.property.1
  have h₁ := sub_nonneg.mpr s.property.2
  symm
  apply eq_chord <;>
    rw [← sq_le_sq₀ dist_nonneg (by positivity), sq_tensor, mul_pow, sq_tensor, mul_add]
  · rw [dist_chord_left, dist_chord_left, mul_pow, mul_pow]
  · rw [dist_chord_right, dist_chord_right, mul_pow, mul_pow]

lemma wMap_tensor : WMap₂ (tensor : StateSpace A t ι → StateSpace A t κ → _) := by
  constructor
  · refine continuous_iff_val.mpr ?_
    simp only [Function.uncurry, val_tensor]
    exact AmbientSpace.wMap_tensor.continuous.comp
      ((isometry_val.continuous.comp continuous_fst).prodMk
        (isometry_val.continuous.comp continuous_snd))
  · intro u v w h
    apply ext
    rw [val_tensor, val_wCenter, val_wCenter, val_wCenter]
    exact AmbientSpace.wMap_tensor.map _ _ _ fun z =>
      (val_tensor ..).symm.trans (congrArg val (h z))

omit [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [A.FlagInterpolation] [A.Fold] in
lemma joint_splits {B L H : DigitBand (ι ⊕ κ)} (p : B.Parts L H) {s : Tail}
    {x : A (Labels (B.pull Sum.inl))} {y : A (Labels (B.pull Sum.inr))} {δ ε η}
    (hx : p.inl.Splits t s x δ) (hy : p.inr.Splits t s y ε) (h : δ + ε ≤ η) :
    p.Splits t s (B.stitch x y) η := by
  cases s <;> obtain ⟨a,d⟩ := hx <;> obtain ⟨b,e⟩ := hy
  · refine ⟨H.stitch a b, ?_⟩
    rw [← DigitBand.stitch_anchor, DigitBand.Parts.splice_stitch]
    exact (DigitBand.dist_stitch ..).trans ((add_le_add d e).trans h)
  · refine ⟨L.stitch a b, ?_⟩
    rw [← DigitBand.stitch_anchor, DigitBand.Parts.splice_stitch]
    exact (DigitBand.dist_stitch ..).trans ((add_le_add d e).trans h)

lemma tails_tensor {a b : Bond} {s : Tail} {j : ℤ} {x : StateSpace A t ι} {y : StateSpace A t κ}
      (hx : x.Tails a s j) (hy : y.Tails b s j) : (x.tensor y).Tails (a+b) s j := by
  intro B i hi
  rw [Bond.delay_add, max_le_iff] at hi
  rw [restrict_tensor]
  exact joint_splits _ (hx _ i hi.1) (hy _ i hi.2) (Bond.fee_add ..)

end Two

theorem ReindexLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] : ReindexLaw where
  val_reindex := Two.val_reindex
  restrict_reindex := Two.restrict_reindex
  rho_reindex := Two.rho_reindex
  isometry_reindex := Two.isometry_reindex
  wMap_reindex := Two.wMap_reindex
  length_reindex := Two.length_reindex
  close_reindex := Two.close_reindex
  localized_reindex := Two.localized_reindex
  tails_reindex := Two.tails_reindex

theorem TensorLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] : TensorLaw where
  val_tensor := Two.val_tensor
  restrict_tensor := Two.restrict_tensor
  rho_tensor := Two.rho_tensor
  sq_tensor := Two.sq_tensor
  wMap_tensor := Two.wMap_tensor
  chord_tensor := Two.chord_tensor
  close_tensor := Two.close_tensor
  localized_tensor := Two.localized_tensor
  length_tensor := Two.length_tensor
  tails_tensor := Two.tails_tensor

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
