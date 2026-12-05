module

public import OAI.Yamabe.Manifolds.Bundle.MixedSections
public import OAI.Yamabe.Sobolev.MixedBasic
public import OAI.Yamabe.Manifolds.Bundle.FiberMaps
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-! # Vector bundle API for mixed Sobolev plots -/

public section

open Yamabe.Sobolev
open Set Filter Topology

namespace Yamabe.Manifolds.Bundle

variable {P Q : Type*} {X : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace Q] [Space Q]
  [TopologicalSpace X] [Space X] [Domain X]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n n' : ℕ∞} {m : ℕ} [HighOrder m]
variable {b : VectorBundle X E} {c : VectorBundle X F}
variable {f f' : P → X → E} {p : P} {x : X} {s : Set P}

private theorem applyCLM {a : P → X → (E →L[ℝ] F)}
    (ha : MixedRegularityWithin n m a s p x) (hf : MixedRegularityWithin n m f s p x) :
    MixedRegularityWithin n m (fun p x => a p x (f p x)) s p x :=
  (ha.prodMk hf).post (SmoothAt.of_contDiff (contDiff_fst.clm_apply contDiff_snd))

namespace MixedSectionWithin

omit [Domain X] [HighOrder m] in
theorem localFrame (hf : b.MixedSectionWithin n m f s p x) :
    MixedRegularityWithin n m (fun q y => (b.frame x y).symm (f q y)) s p x :=
  hf

omit [Domain X] [HighOrder m] in
theorem trivial :
    (1 : VectorBundle X E).MixedSectionWithin n m f s p x ↔ MixedRegularityWithin n m f s p x :=
  Iff.rfl

/-- Changing frame. -/
theorem frame_aux {σ : X → (E ≃L[ℝ] E)} (hσ : b.SmoothFrameAt (n + m) σ x) :
    b.MixedSectionWithin n m f s p x ↔
      MixedRegularityWithin n m (fun q y => (σ y).symm (f q y)) s p x := by
  have hc : Smooth (n + m) (clePair (E := E) (F := E)) := smooth_induced continuous_clePair
  have ht : MixedRegularityWithin n m (fun (_ : P) y => clePair ((b.frame x y)⁻¹ * σ y)) s p x :=
    MixedRegularityWithin.space (hc.comp_smoothAt hσ)
  constructor
  · intro hf
    refine (applyCLM ht.snd hf.localFrame).congr (.of_forall fun z => ?_)
    change _ = (σ _).symm (b.frame _ _ ((b.frame _ _).symm _))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  · intro hf
    refine (applyCLM ht.fst hf).congr (.of_forall fun z => ?_)
    change _ = (b.frame _ _).symm (σ _ ((σ _).symm _))
    rw [ContinuousLinearEquiv.apply_symm_apply]

omit [Domain X] [HighOrder m] in
theorem of_le (hf : b.MixedSectionWithin n m f s p x) (hn : n' ≤ n) :
    b.MixedSectionWithin n' m f s p x :=
  hf.localFrame.of_le hn

omit [Domain X] [HighOrder m] in
theorem lower (hf : b.MixedSectionWithin n m f s p x) {m' : ℕ} [HighOrder m'] (hm : m' ≤ m) :
    b.MixedSectionWithin n m' f s p x :=
  hf.localFrame.lower hm

omit [HighOrder m] [Domain X] in
theorem mono_of_mem_nhdsWithin (hf : b.MixedSectionWithin n m f s p x)
    {s' : Set P} (hs : s ∈ 𝓝[s'] p) : b.MixedSectionWithin n m f s' p x :=
  hf.localFrame.mono_of_mem_nhdsWithin hs

omit [HighOrder m] [Domain X] in
theorem mono (hf : b.MixedSectionWithin n m f s p x) {s' : Set P} (hs : s' ⊆ s) :
    b.MixedSectionWithin n m f s' p x :=
  hf.localFrame.mono hs

omit [Domain X] [HighOrder m] in
theorem insert_self (hf : b.MixedSectionWithin n m f s p x) : b.MixedSectionWithin n m f
    (insert p s) p x :=
  hf.localFrame.insert_self

omit [Domain X] [HighOrder m] in
theorem congr (hf : b.MixedSectionWithin n m f s p x)
    (he : ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x), f' z.1 z.2 = f z.1 z.2) :
    b.MixedSectionWithin n m f' s p x :=
  hf.localFrame.congr (he.mono fun _ h => congrArg _ h)

theorem eventually (hf : b.MixedSectionWithin n m f s p x) (hb : b.RegularAt (n + m) x) :
    ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x), b.MixedSectionWithin n m f s z.1 z.2 := by
  have hb' := hb.2
  rw [nhdsWithin_univ, insert_eq_of_mem (mem_univ _)] at hb'
  filter_upwards [continuousWithinAt_snd.tendsto.eventually hb', hf.localFrame.eventually] with z hb hf
  exact (frame_aux hb.2).mpr hf

omit [HighOrder m] [Domain X] in
theorem reparamW {r : Q → P} {t : Set Q} {q : Q}
    (hf : b.MixedSectionWithin n m f s (r q) x) (hr : SmoothWithin n r t q)
    (hm : ∀ᶠ q' in 𝓝[t] q, r q' ∈ s) :
    b.MixedSectionWithin n m (fun q' => f (r q')) t q x :=
  hf.localFrame.reparamW hr hm

omit [HighOrder m] in
theorem joint (hf : b.MixedSectionWithin n m f s p x)
    {r : ℕ} (hr : r ≤ n) (hm : r + 3 ≤ m) :
    (b.pull Prod.snd).SmoothSectionWithin r (fun z : P × X => f z.1 z.2) (s ×ˢ univ) (p, x) :=
  hf.localFrame.joint hr hm

theorem left (hf : b.MixedSectionWithin n m f s p x) :
    SmoothWithin n (fun p' => f p' x) s p := by
  have hh := (Smooth.of_contDiff (b.frame x x).contDiff).comp_smoothWithin hf.localFrame.left
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hh

omit [HighOrder m] in
theorem right (hf : b.MixedSectionWithin n m f s p x)
    {r : ℕ} (hm : r + 3 ≤ m) :
    b.SmoothSectionAt r (f p) x :=
  hf.localFrame.right hm

theorem space {g : X → E} (hg : b.SmoothSectionAt (n + m) g x) :
    b.MixedSectionWithin n m (fun (_ : P) x => g x) s p x :=
  MixedRegularityWithin.space hg

omit [Domain X] in
theorem of_joint [FiniteDimensional ℝ E]
    (hf : (b.pull Prod.snd).SmoothSectionWithin (n + m) (fun z => f z.1 z.2)
      (insert p s ×ˢ univ) (p, x)) :
    b.MixedSectionWithin n m f s p x :=
  MixedRegularityWithin.of_joint_normed hf

omit [Domain X] in
theorem prodMk {g : P → X → F}
    (hf : b.MixedSectionWithin n m f s p x) (hg : c.MixedSectionWithin n m g s p x) :
    (b.sum c).MixedSectionWithin n m (fun p x => (f p x, g p x)) s p x :=
  hf.localFrame.prodMk hg.localFrame

theorem fst {g : P → X → E × F} (hg : (b.sum c).MixedSectionWithin n m g s p x) :
    b.MixedSectionWithin n m (fun p x => (g p x).1) s p x :=
  hg.localFrame.fst

theorem snd {g : P → X → E × F} (hg : (b.sum c).MixedSectionWithin n m g s p x) :
    c.MixedSectionWithin n m (fun p x => (g p x).2) s p x :=
  hg.localFrame.snd

theorem zero : b.MixedSectionWithin n m (fun (_ : P) (_ : X) => 0) s p x := by
  unfold MixedSectionWithin
  simp only [map_zero]
  exact MixedRegularityWithin.const

theorem add (hf : b.MixedSectionWithin n m f s p x) (hg : b.MixedSectionWithin n m f' s p x) :
    b.MixedSectionWithin n m (fun p x => f p x + f' p x) s p x := by
  unfold MixedSectionWithin
  simp only [map_add]
  exact (hf.localFrame.prodMk hg.localFrame).post (SmoothAt.of_contDiff contDiff_add)

theorem neg (hf : b.MixedSectionWithin n m f s p x) :
    b.MixedSectionWithin n m (fun p x => -f p x) s p x := by
  unfold MixedSectionWithin
  simp only [map_neg]
  exact hf.localFrame.post (SmoothAt.of_contDiff contDiff_neg)

theorem sub (hf : b.MixedSectionWithin n m f s p x) (hg : b.MixedSectionWithin n m f' s p x) :
    b.MixedSectionWithin n m (fun p x => f p x - f' p x) s p x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul {a : P → X → ℝ} (ha : MixedRegularityWithin n m a s p x)
    (hf : b.MixedSectionWithin n m f s p x) :
    b.MixedSectionWithin n m (fun p x => a p x • f p x) s p x := by
  unfold MixedSectionWithin
  simp only [map_smul]
  exact (ha.prodMk hf.localFrame).post (SmoothAt.of_contDiff (contDiff_fst.smul contDiff_snd))

theorem clm_apply {a : P → X → (E →L[ℝ] F)}
    (ha : (b.hom c).MixedSectionWithin n m a s p x) (hf : b.MixedSectionWithin n m f s p x) :
    c.MixedSectionWithin n m (fun p x => a p x (f p x)) s p x := by
  refine (applyCLM ha.localFrame hf.localFrame).congr (.of_forall fun z => ?_)
  change _ = (c.frame _ _).symm (a _ _ (b.frame _ _ ((b.frame _ _).symm _)))
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem post {h : X → E → F}
    (hf : b.MixedSectionWithin n m f s p x) (hh : b.SmoothFiberMapAt c (n + m) h x) :
    c.MixedSectionWithin n m (fun p x => h x (f p x)) s p x := by
  unfold SmoothFiberMapAt SmoothFiberMapWithin at hh
  have hn := hh.self_of_nhdsWithin (mem_insert ..)
  rw [insert_eq_of_mem (mem_univ _), preimage_univ] at hn
  refine ((MixedRegularityWithin.space_id.prodMk hf.localFrame).post (hn _)).congr (.of_forall fun z => ?_)
  simp only [inFrames, ContinuousLinearEquiv.apply_symm_apply]

theorem postFam {A : Type} [TopologicalSpace A] [Space A]
    {g : A → X → E} {h : A → X → E → F} {q : A} {t : Set A}
    (hg : b.MixedSectionWithin n m g t q x)
    (hh : (b.pull Prod.snd).SmoothFiberMapWithin (c.pull Prod.snd) (n + m)
      (fun z => h z.1 z.2) (insert q t ×ˢ univ) (q, x)) :
    c.MixedSectionWithin n m (fun q x => h q x (g q x)) t q x := by
  unfold SmoothFiberMapWithin at hh
  have hn := hh.self_of_nhdsWithin (mem_insert ..)
  refine ((((MixedRegularityWithin.param smoothWithin_id).prodMk MixedRegularityWithin.space_id).prodMk hg.localFrame).postW
    (hn _) (eventually_mem_nhdsWithin.mono fun _ => mem_insert_of_mem _)).congr
      (.of_forall fun z => ?_)
  simp only [inFrames, frame_pull, id_eq, ContinuousLinearEquiv.apply_symm_apply]

omit [Domain X] in
theorem slice [FiniteDimensional ℝ E] {t : Set Q} {q : Q}
    (hf : b.MixedSectionWithin n m f s p x) : b.MixedSectionWithin n' m (fun _ => f p) t q x :=
  hf.localFrame.slice

end MixedSectionWithin

namespace MixedSection

omit [HighOrder m] [Domain X] in
theorem vmixW (hf : b.MixedSection n m f p x) : b.MixedSectionWithin n m f s p x :=
  hf.mono (subset_univ _)

omit [Domain X] [HighOrder m] in
theorem congr (hf : b.MixedSection n m f p x)
    (he : ∀ᶠ z in 𝓝 (p, x), f' z.1 z.2 = f z.1 z.2) :
    b.MixedSection n m f' p x :=
  MixedSectionWithin.congr hf (he.filter_mono nhdsWithin_le_nhds)

theorem eventually (hf : b.MixedSection n m f p x) (hb : b.RegularAt (n + m) x) :
    ∀ᶠ z in 𝓝 (p, x), b.MixedSection n m f z.1 z.2 := by
  simpa only [insert_eq_of_mem (mem_univ _), univ_prod_univ, nhdsWithin_univ] using
    MixedSectionWithin.eventually hf hb

omit [HighOrder m] [Domain X] in
theorem reparam {r : Q → P} {q : Q}
    (hf : b.MixedSection n m f (r q) x) (hr : SmoothAt n r q) :
    b.MixedSection n m (fun q' => f (r q')) q x :=
  hf.reparamW hr (.of_forall fun _ => trivial)

omit [HighOrder m] in
theorem joint (hf : b.MixedSection n m f p x)
    {r : ℕ} (hr : r ≤ n) (hm : r + 3 ≤ m) :
    (b.pull Prod.snd).SmoothSectionAt r (fun z : P × X => f z.1 z.2) (p, x) := by
  simpa only [SmoothSectionAt, univ_prod_univ] using MixedSectionWithin.joint hf hr hm

theorem left (hf : b.MixedSection n m f p x) :
    SmoothAt n (fun p' => f p' x) p :=
  MixedSectionWithin.left hf

omit [Domain X] in
theorem of_joint [FiniteDimensional ℝ E]
    (hf : (b.pull Prod.snd).SmoothSectionAt (n + m) (fun z => f z.1 z.2) (p, x)) :
    b.MixedSection n m f p x := by
  apply MixedSectionWithin.of_joint
  simpa only [SmoothSectionAt, insert_eq_of_mem (mem_univ _), univ_prod_univ] using hf

theorem postFam {A : Type} [TopologicalSpace A] [Space A]
    {g : A → X → E} {h : A → X → E → F} {q : A}
    (hg : b.MixedSection n m g q x)
    (hh : (b.pull Prod.snd).SmoothFiberMapAt (c.pull Prod.snd) (n + m)
      (fun z => h z.1 z.2) (q, x)) :
    c.MixedSection n m (fun q x => h q x (g q x)) q x := by
  apply MixedSectionWithin.postFam hg
  simpa only [SmoothFiberMapAt, insert_eq_of_mem (mem_univ _), univ_prod_univ] using hh

end MixedSection

end Yamabe.Manifolds.Bundle

end
end OAI

namespace OAI

/-! # Vector bundle API for mixed Sobolev plots -/

public section

open Yamabe.Sobolev
open Set Filter Topology

namespace Yamabe.Manifolds.Bundle

variable {P Q : Type*} {X : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace Q] [Space Q]
  [TopologicalSpace X] [Space X] [Domain X]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n n' : ℕ∞} {m : ℕ} [HighOrder m]
variable {b : VectorBundle X E} {c : VectorBundle X F}
variable {f f' : P → X → E} {p : P} {x : X} {s : Set P}

namespace MixedSectionWithin

/-- Changing frame. -/
theorem frame {σ : X → (E ≃L[ℝ] E)} (hσ : b.SmoothFrameAt (n + m) σ x) :
    b.MixedSectionWithin n m f s p x ↔
      MixedRegularityWithin n m (fun q y => (σ y).symm (f q y)) s p x :=
  frame_aux hσ

end MixedSectionWithin

namespace MixedSection

end MixedSection

end Yamabe.Manifolds.Bundle

namespace Yamabe.Manifolds.Bundle.MixedSectionWithin
attribute [jet] prodMk zero add neg sub smul
attribute [jet low] space
end Yamabe.Manifolds.Bundle.MixedSectionWithin

end

end OAI
