module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Grading
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Convexity

/-!
# Interpolation of tensor products of tight states
-/

@[expose] public noncomputable section
open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

namespace Microstates

variable [Finite ι] [Finite κ] {K : Type*} [TopologicalSpace K]
variable (d : Microstates) [Facts]

lemma wMap_of_realizes {f : d.Pad ι → d.Pad κ}
    (g : ∀ n, d.A (Board n ι) → d.A (Board n κ))
    (hc : Continuous f) (hg : ∀ n, WMap (g n))
    (h : ∀ ⦃a x⦄, Realizes a x → Realizes (fun n => g n (a n)) (f x)) :
    WMap f where
  continuous := hc
  map x y he := by
    obtain ⟨a,ha⟩ := exists_realizesC x
    let b (n) : C(Circle, d.A (Board n κ)) :=
      ⟨_, (hg n).continuous.comp (a n).continuous⟩
    have hb : RealizesC b y := by
      intro s t ht
      rw [← he]
      exact h (ha ht)
    exact (h ha.wCenter).unique (hb.wCenter.congr
      (.of_forall fun n => ((hg n).map (a n) (b n) (fun _ => rfl)).symm))

@[fun_prop] lemma continuous_reindex (e : ι ≃ κ) : Continuous (d.reindex e) :=
  (d.isometry_reindex e).continuous

lemma wMap_reindex (e : ι ≃ κ) : WMap (d.reindex e) :=
  d.wMap_of_realizes (fun _ => busReindex e) (d.continuous_reindex e)
    (fun _ => PreservesInterpolation.wMap_run _) (fun _ _ h => h.reindex e)

lemma reindex_chord (e : ι ≃ κ) (x y : d.Pad ι) (t : I) :
    d.reindex e (chord x y t) = chord (d.reindex e x) (d.reindex e y) t :=
  (d.isometry_reindex e).map_chord ..

lemma tensor_chord (x y : d.Pad ι) (a b : d.Pad κ) (t : I) :
    d.tensor (chord x y t) (chord a b t) = chord (d.tensor x a) (d.tensor y b) t := by
  refine ((x.realizes.chord y.realizes t).tensor (a.realizes.chord b.realizes t)).unique
    (((x.realizes.tensor a.realizes).chord (y.realizes.tensor b.realizes) t).congr
      (.of_forall fun n => ?_))
  simp only [busTensor, ← run_chord]
  exact congrArg _ (chord_pack (x.rep n) (y.rep n) (a.rep n) (b.rep n) t)

@[fun_prop] lemma continuous_tensor {x : K → d.Pad ι} {y : K → d.Pad κ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun k => d.tensor (x k) (y k)) := by
  rw [continuous_iff_continuousAt]
  intro k
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa [← sq_tensor, Real.sqrt_sq dist_nonneg] using
    ((((hx.tendsto k).dist tendsto_const_nhds (b:=x k)).pow 2).add
      (((hy.tendsto k).dist tendsto_const_nhds (b:=y k)).pow 2)).sqrt

lemma wMap_tensor : WMap₂ (d.tensor (ι:=ι) (κ:=κ)) where
  continuous := d.continuous_tensor continuous_fst continuous_snd
  map x y z h := by
    obtain ⟨a,ha⟩ := exists_realizesC x
    obtain ⟨b,hb⟩ := exists_realizesC y
    let c (n) : C(Circle, d.A (Board n ι × Board n κ)) :=
      ⟨_, PreservesInterpolation.wMap_pack.continuous.comp ((a n).continuous.prodMk (b n).continuous)⟩
    let e (n) := (ComplexDigits.binary (n+n) ι κ).toEquiv.symm
    let v (n) : C(Circle, d.A (Board n (ι ⊕ κ))) :=
      ⟨_, (PreservesInterpolation.wMap_run (e n)).continuous.comp (c n).continuous⟩
    have hv : RealizesC v z := by
      intro s t ht
      rw [← h]
      exact (ha ht).tensor (hb ht)
    refine (ha.wCenter.tensor hb.wCenter).unique (hv.wCenter.congr (.of_forall fun n => ?_))
    exact ((congrArg (run (e n)) (PreservesInterpolation.wMap_pack.map (a n) (b n) (c n) (fun _ => rfl))).trans
      ((PreservesInterpolation.wMap_run (e n)).map (c n) (v n) (fun _ => rfl))).symm

variable [fi : Finite α] {S : α → Type} [∀ i, Finite (S i)]

lemma tensorFamily_chord (x y : ∀ i, d.Pad (S i)) (t : I) :
    d.tensorFamily (fun i => chord (x i) (y i) t) = chord (d.tensorFamily x) (d.tensorFamily y) t := by
  induction α, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel α i ih =>
    rw [tensorFamily_splitAt _ _ i, ih, tensor_chord, reindex_chord, tensorFamily_splitAt _ x i, tensorFamily_splitAt _ y i]

@[fun_prop] lemma continuous_tensorFamily {x : K → ∀ i, d.Pad (S i)}
    (hx : ∀ i, Continuous (fun k => x k i)) :
    Continuous (fun k => d.tensorFamily (x k)) := by
  induction α, fi using nary_induction_fin with
  | empty => exact continuous_of_indiscreteTopology
  | peel α i ih =>
    conv => enter [1,k]; rw [tensorFamily_splitAt _ _ i]
    exact (d.continuous_reindex _).comp (d.continuous_tensor (hx i) (ih (fun j => hx j)))

lemma tensorFamily_wCenter (x : ∀ i, C(Circle, d.Pad (S i))) (v : C(Circle, d.Pad (Sigma S)))
    (h : ∀ z, d.tensorFamily (fun i => x i z) = v z) :
    d.tensorFamily (fun i => wCenter (x i)) = wCenter v := by
  induction α, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel α i ih =>
    let r : C(Circle, d.Pad (Σ j : {j // j ≠ i}, S j)) :=
      ⟨fun z => d.tensorFamily (fun j => x j z), d.continuous_tensorFamily (fun j => (x j).continuous)⟩
    let t : C(Circle, d.Pad (S i ⊕ _)) :=
      ⟨_, d.continuous_tensor (x i).continuous r.continuous⟩
    rw [tensorFamily_splitAt _ _ i, ih (fun j => x j) r (fun _ => rfl),
      d.wMap_tensor.map (x i) r t (fun _ => rfl)]
    exact (d.wMap_reindex _).map t v (fun z =>
      (d.tensorFamily_splitAt (fun j => x j z) i).symm.trans (h z))

lemma tensorRows_chord (x y : α → d.Pad ι) (t : I) :
    d.tensorRows (fun i => chord (x i) (y i) t) = chord (d.tensorRows x) (d.tensorRows y) t := by
  unfold tensorRows
  rw [tensorFamily_chord, reindex_chord]

@[fun_prop] lemma continuous_tensorRows {x : K → α → d.Pad ι}
    (hx : ∀ i, Continuous (fun k => x k i)) :
    Continuous (fun k => d.tensorRows (x k)) :=
  (d.continuous_reindex _).comp (d.continuous_tensorFamily hx)

lemma tensorRows_wCenter (x : α → C(Circle, d.Pad ι)) (v : C(Circle, d.Pad (α × ι)))
    (h : ∀ z, d.tensorRows (fun i => x i z) = v z) :
    d.tensorRows (fun i => wCenter (x i)) = wCenter v := by
  let r : C(Circle, d.Pad (Σ _ : α, ι)) :=
    ⟨fun z => d.tensorFamily (fun i => x i z), d.continuous_tensorFamily (fun i => (x i).continuous)⟩
  rw [tensorRows, d.tensorFamily_wCenter x r (fun _ => rfl)]
  exact (d.wMap_reindex _).map r v h

lemma tensorScalars_chord (x y : α → d.Pad Unit) (t : I) :
    d.tensorScalars (fun i => chord (x i) (y i) t) = chord (d.tensorScalars x) (d.tensorScalars y) t := by
  unfold tensorScalars
  rw [tensorFamily_chord, reindex_chord]

@[fun_prop] lemma continuous_tensorScalars {x : K → α → d.Pad Unit}
    (hx : ∀ i, Continuous (fun k => x k i)) :
    Continuous (fun k => d.tensorScalars (x k)) :=
  (d.continuous_reindex _).comp (d.continuous_tensorFamily hx)

lemma tensorScalars_wCenter (x : α → C(Circle, d.Pad Unit)) (v : C(Circle, d.Pad α))
    (h : ∀ z, d.tensorScalars (fun i => x i z) = v z) :
    d.tensorScalars (fun i => wCenter (x i)) = wCenter v := by
  let r : C(Circle, d.Pad (Σ _ : α, Unit)) :=
    ⟨fun z => d.tensorFamily (fun i => x i z), d.continuous_tensorFamily (fun i => (x i).continuous)⟩
  rw [tensorScalars, d.tensorFamily_wCenter x r (fun _ => rfl)]
  exact (d.wMap_reindex _).map r v h

lemma lipschitz_splitGrade : LipschitzWith 1 (d.splitGrade (ι:=ι) (κ:=κ)) :=
  .of_dist_le_mul (fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact max_le (d.dist_leftGrade x y) (d.dist_rightGrade x y))

@[fun_prop] lemma continuous_splitGrade : Continuous (d.splitGrade (ι:=ι) (κ:=κ)) :=
  d.lipschitz_splitGrade.continuous

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
