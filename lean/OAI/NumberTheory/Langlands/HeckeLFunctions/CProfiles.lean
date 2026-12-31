module

public import OAI.NumberTheory.Langlands.WeightMoments
public import OAI.LinearAlgebra.Langlands.Complexif.ComplexificationBasic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dvs

/-!
# Complex divisor profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open CompactlySupported

variable {Z : Type} [TopologicalSpace Z]

/-- Compactly supported complex functions with prescribed open graph permission. -/
def CcOnC (U : Set Z) : Submodule ℂ C_c(Z, ℂ) where
  carrier := {f | tsupport f ⊆ U}
  zero_mem' := by simp
  add_mem' hf hg := (tsupport_add _ _).trans (Set.union_subset hf hg)
  smul_mem' a f hf := (tsupport_smul_subset_right (fun _ => a) _).trans hf

namespace Permission

open LinearAlgebra.Langlands

/-- Split a complex function into real and imaginary parts. -/
def splitCC : C_c(Z, ℂ) →ₗ[ℂ] Complexif C_c(Z, ℝ) where
  toFun f :=
    ⟨⟨⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩,
      f.hasCompactSupport.comp_left (g := Complex.re) Complex.zero_re⟩,
      ⟨⟨fun z => (f z).im, Complex.continuous_im.comp f.continuous⟩,
        f.hasCompactSupport.comp_left (g := Complex.im) Complex.zero_im⟩⟩
  map_add' f g := by ext <;> simp
  map_smul' c f := by ext <;> simp

@[simp] lemma splitCC_re (f : C_c(Z, ℂ)) (z) : (splitCC f).re z = (f z).re := rfl
@[simp] lemma splitCC_im (f : C_c(Z, ℂ)) (z) : (splitCC f).im z = (f z).im := rfl


def joinCC : Complexif C_c(Z, ℝ) →ₗ[ℂ] C_c(Z, ℂ) :=
  Complexif.lift ccOfReal

lemma joinCC_apply (x : Complexif C_c(Z, ℝ)) :
    joinCC x = ccOfReal x.re + Complex.I • ccOfReal x.im :=
  Complexif.lift_apply ..

@[simp] lemma joinCC_re (x : Complexif C_c(Z, ℝ)) (z) : (joinCC x z).re = x.re z := by
  simp [joinCC_apply]

@[simp] lemma joinCC_im (x : Complexif C_c(Z, ℝ)) (z) : (joinCC x z).im = x.im z := by
  simp [joinCC_apply]

lemma ofReal_mem {U : Set Z} {f : C_c(Z, ℝ)} (hf : f ∈ CcOn U) :
    ccOfReal f ∈ CcOnC U := by
  change tsupport (ccOfReal f : Z → ℂ) ⊆ U
  have : (ccOfReal f : Z → ℂ) = Complex.ofReal ∘ (f : Z → ℝ) :=
    funext (ccOfReal_apply f)
  rw [this]
  exact (tsupport_comp_subset Complex.ofReal_zero _).trans hf

lemma joinCC_mem {U : Set Z} (x : Complexif C_c(Z, ℝ))
    (hr : x.re ∈ CcOn U) (hi : x.im ∈ CcOn U) :
    joinCC x ∈ CcOnC U := by
  rw [joinCC_apply]
  exact (CcOnC U).add_mem (ofReal_mem hr) ((CcOnC U).smul_mem _ (ofReal_mem hi))

def splitOn (U : Set Z) : CcOnC U →ₗ[ℂ] Complexif (CcOn U) where
  toFun f :=
    ⟨⟨(splitCC f.val).re, (tsupport_comp_subset (g := Complex.re) Complex.zero_re ⇑f.val).trans f.prop⟩,
      ⟨(splitCC f.val).im, (tsupport_comp_subset (g := Complex.im) Complex.zero_im ⇑f.val).trans f.prop⟩⟩
  map_add' f g := by ext <;> simp
  map_smul' c f := by ext <;> simp

variable (P : Permission Z) (Y : Type) [TopologicalSpace Y]

/-- Complex divisor profiles. -/
abbrev DvsC := Complexif (P.Dvs Y)

/-- Vertex coordinate. -/
def vertexC (i : Fin P.n) : P.DvsC Y →ₗ[ℂ] C_c(Y, ℂ) :=
  joinCC.comp (Complexif.map ((LinearMap.proj i).comp (.fst ..)))

/-- Edge coordinate. -/
def edgeC (p : PairIdx P.n) : P.DvsC Y →ₗ[ℂ] C_c(Z, ℂ) :=
  joinCC.comp (Complexif.map ((Submodule.subtype _).comp
    ((LinearMap.proj p).comp (.snd ..))))

lemma vertexC_apply (h : P.DvsC Y) (i) :
    P.vertexC Y i h = ccOfReal (h.re.1 i) + Complex.I • ccOfReal (h.im.1 i) :=
  joinCC_apply _

lemma edgeC_apply (h : P.DvsC Y) (p) :
    P.edgeC Y p h = ccOfReal (h.re.2 p).val + Complex.I • ccOfReal (h.im.2 p).val :=
  joinCC_apply _

lemma edgeC_mem (h : P.DvsC Y) (p) : P.edgeC Y p h ∈ CcOnC (P.perm p) :=
  joinCC_mem _ (h.re.2 p).prop (h.im.2 p).prop

/-- Complex unary divisor. -/
def unaryC (i : Fin P.n) : C_c(Y, ℂ) →ₗ[ℂ] P.DvsC Y :=
  (Complexif.map (P.unary Y i)).comp splitCC

/-- Complex graph divisor. -/
def graphC (p : PairIdx P.n) : CcOnC (P.perm p) →ₗ[ℂ] P.DvsC Y :=
  (Complexif.map (P.graph Y p)).comp (splitOn _)


@[simp] lemma vertexC_re (i h y) : (P.vertexC Y i h y).re = h.re.1 i y := by
  simp [vertexC_apply]
@[simp] lemma edgeC_re (p h z) : (P.edgeC Y p h z).re = (h.re.2 p).val z := by
  simp [edgeC_apply]
@[simp] lemma unaryC_re (i f) :
    (P.unaryC Y i f).re = P.unary Y i (splitCC f).re := rfl
@[simp] lemma graphC_re (p f) :
    (P.graphC Y p f).re = P.graph Y p (splitOn _ f).re := rfl
@[simp] lemma splitOn_re (U : Set Z) (f : CcOnC U) (z) :
    (splitOn U f).re.val z = (f.val z).re := rfl

@[simp] lemma vertexC_im (i h y) : (P.vertexC Y i h y).im = h.im.1 i y := by
  simp [vertexC_apply]
@[simp] lemma edgeC_im (p h z) : (P.edgeC Y p h z).im = (h.im.2 p).val z := by
  simp [edgeC_apply]
@[simp] lemma unaryC_im (i f) :
    (P.unaryC Y i f).im = P.unary Y i (splitCC f).im := rfl
@[simp] lemma graphC_im (p f) :
    (P.graphC Y p f).im = P.graph Y p (splitOn _ f).im := rfl
@[simp] lemma splitOn_im (U : Set Z) (f : CcOnC U) (z) :
    (splitOn U f).im.val z = (f.val z).im := rfl

lemma extC {x y : P.DvsC Y}
    (hv : ∀ i, P.vertexC Y i x = P.vertexC Y i y)
    (he : ∀ p, P.edgeC Y p x = P.edgeC Y p y) :
    x = y := by
  apply Complexif.ext
  · refine Prod.ext (funext fun i => ?_) (funext fun p => Subtype.ext ?_)
    · ext z; rw [← vertexC_re, ← vertexC_re, hv]
    · ext z; rw [← edgeC_re, ← edgeC_re, he]
  · refine Prod.ext (funext fun i => ?_) (funext fun p => Subtype.ext ?_)
    · ext z; rw [← vertexC_im, ← vertexC_im, hv]
    · ext z; rw [← edgeC_im, ← edgeC_im, he]

@[simp] lemma vertex_unary (i j f) :
    P.vertexC Y i (P.unaryC Y j f) = if i = j then f else 0 := by
  obtain rfl|h := eq_or_ne i j
  · ext1; apply Complex.ext <;> simp
  · ext1; apply Complex.ext <;> simp [h]

@[simp] lemma edge_graph (p q f) :
    P.edgeC Y p (P.graphC Y q f) = if p = q then f.val else 0 := by
  obtain rfl|h := eq_or_ne p q
  · ext1; apply Complex.ext <;> simp
  · ext1; apply Complex.ext <;> simp [h]

@[simp] lemma vertex_graph (i p f) : P.vertexC Y i (P.graphC Y p f) = 0 := by
  ext1; apply Complex.ext <;> simp

@[simp] lemma edge_unary (p i f) : P.edgeC Y p (P.unaryC Y i f) = 0 := by
  ext1; apply Complex.ext <;> simp

end Permission
end OAI.NumberTheory.Langlands.HeckeLFunctions
