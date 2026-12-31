module

public import OAI.NumberTheory.Langlands.ArchIndMap
public import OAI.NumberTheory.Langlands.ArchIndRegular
import OAI.NumberTheory.Langlands.IndSpec.Projection
import OAI.NumberTheory.Langlands.HilbRep.SmoothTranspose
import OAI.NumberTheory.Langlands.ContragredientPairing
import OAI.NumberTheory.Langlands.Continuity

/-!
# Smooth induction preserves dense range

A smooth intertwiner T is closable in Hilbert norm: the closed graph
relation on Hilbert spaces restricts to T on smooth vectors, as T has an
adjoint densely defined by smooth transposition. We formulate this via
continuous linear forms.

Project onto compact sections an elementary pair φ(x)v, φ(x)Tv.
Then the values of the resulting sections remain in the graph relation.
This persists upon smooth convolution, yielding sections related by the
induced smooth map. If T has dense range, we get a Hilbert-dense subspace
in the range of the induced map. By stability this also gives smooth density.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped InnerProductSpace

namespace HilbRep

variable {M : Type} [Group M] [TopologicalSpace M] [IsMatrixLie M]
  {π σ : HilbRep M} (T : π.Smooth →L[ℂ] σ.Smooth)
  (ht : ∀ m v, T (π.sρ m v) = σ.sρ m (T v))

def Rel (x : π) (y : σ) : Prop :=
  ∀ (p : π →L[ℂ] ℂ) (q : σ →L[ℂ] ℂ),
    (∀ v, p v.val = q (T v).val) → p x = q y

variable {T} {x : π} {y : σ}

lemma Rel.smul (h : Rel T x y) (c : ℂ) : Rel T (c • x) (c • y) := by
  intro p q e
  rw [map_smul, map_smul, h p q e]

lemma Rel.integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → π} {g : X → σ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ i, Rel T (f i) (g i)) :
    Rel T (∫ i, f i ∂μ) (∫ i, g i ∂μ) := by
  intro p q e
  rw [← p.integral_comp_comm hf, ← q.integral_comp_comm hg]
  simp only [fun i => h i p q e]

lemma exists_paired (ρ : HilbRep M) : ∃ ρ' : HilbRep M, ∃ e, ρ'.Paired ρ e := by
  obtain ⟨a, ha⟩ := ρ.isIso_conj_conj
  exact ⟨_, _, (ρ.conj.paired_conj_dual.pre ha).symm⟩

include ht

lemma Rel.act (h : Rel T x y) (m) : Rel T (π.ρ m x) (σ.ρ m y) := by
  intro p q e
  refine h (p.comp (π.ρ m)) (q.comp (σ.ρ m)) fun v => ?_
  have hm := e (π.sρ m v)
  rw [ht] at hm
  exact hm

lemma Rel.eq {u : π.Smooth} {v : σ.Smooth} (h : Rel T u.val v.val) : T u = v := by
  obtain ⟨π', e, he⟩ := exists_paired π
  obtain ⟨σ', d, hd⟩ := exists_paired σ
  obtain ⟨U, -, hadj⟩ := exists_smooth_transpose he hd T ht
  apply Smooth.ext
  apply ext_inner_left ℂ
  intro w
  obtain ⟨w, rfl⟩ := d.surjective w
  refine σ'.denseRange_sVal.induction_on w
    (isClosed_eq (d.continuous.inner continuous_const) (d.continuous.inner continuous_const))
    fun z => ?_
  change ⟪d z.val, (T u).val⟫_ℂ = _
  rw [← hadj]
  exact h (innerSL ℂ (e (U z).val)) (innerSL ℂ (d z.val)) (hadj z)

end HilbRep

namespace IndSpec.Geometry

open MeasureTheory.Langlands

open HilbRep

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsMatrixLie G] [IsMatrixLie M]
  {s : IndSpec G P M} [s.Sound] (d : s.Geometry)
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

include d

lemma sect_smoothing (τ : HilbRep M) (F : s.sections τ) {a : G → ℂ}
    (ha : LieTheory.Langlands.Smooth a) (hs : HasCompactSupport a) (k : s.K) :
    s.sect τ ((s.ind τ).smoothing μ a (s.encode τ F)) k =
      ∫ g, a g • F.val (k * g) ∂μ := by
  let := d.compact
  let := d.complete_onK τ
  let v := (s.ind τ).smoothing μ a (s.encode τ F)
  let φ g := a g • s.restrEquiv τ (s.shift τ g F)
  have hi : Integrable φ μ :=
    (ha.continuous.smul (s.continuous_restr_shift τ F)).integrable_of_hasCompactSupport
      hs.smul_right
  have he : s.restrEquiv τ ⟨_, s.sect_mem τ v⟩ = ∫ g, φ g ∂μ := by
    apply s.encodeK_injective
    rw [encodeK_restrEquiv, encode_sect,
      ← (s.encodeK τ).integral_comp_comm hi,
      HilbRep.val_smoothing _ _ ha hs,
      HilbRep.op_apply _ ((s.ind τ).integrable_smul_ρ_compact μ ha.continuous hs)]
    simp only [φ, map_smul, encodeK_restrEquiv, encode_shift]
  change s.kEval τ k (s.restrEquiv τ ⟨_, s.sect_mem τ v⟩) = _
  rw [he, ← (s.kEval τ k).integral_comp_comm hi]
  simp only [φ, map_smul, kEval_apply, restrEquiv_apply, shift_apply]


variable {τ τ' : HilbRep M}
  {T : τ.Smooth →L[ℂ] τ'.Smooth}
  (ht : ∀ m v, T (τ.sρ m v) = τ'.sρ m (T v))
  {S : (s.ind τ).Smooth →L[ℂ] (s.ind τ').Smooth}
  (hs : ∀ g v, S ((s.ind τ).sρ g v) = (s.ind τ').sρ g (S v))
  (he : ∀ v, s.eval τ' (S v) = T (s.eval τ v))

include ht hs he

include μ in
lemma mem_closure (F : s.sections τ) (F' : s.sections τ')
    (hr : ∀ k : s.K, Rel T (F.val k) (F'.val k)) :
    s.encode τ' F' ∈ ((s.ind τ').sVal.comp S).range.topologicalClosure := by
  have allRel (x) : Rel T (F.val x) (F'.val x) := by
    obtain ⟨p, k, rfl⟩ := d.factorization x
    rw [F.property.2, F'.property.2]
    exact ((hr k).act ht _).smul _
  apply (s.ind τ').mem_closure_of_smooth_op μ
  intro a ha hc
  let v := (s.ind τ).smoothing μ a (s.encode τ F)
  let w := (s.ind τ').smoothing μ a (s.encode τ' F')
  have hk (k : s.K) : Rel T (s.sect τ v k) (s.sect τ' w k) := by
    rw [sect_smoothing d μ _ _ ha hc, sect_smoothing d μ _ _ ha hc]
    exact Rel.integral
      ((ha.continuous.smul (F.property.1.comp (continuous_const.mul continuous_id)))
        |>.integrable_of_hasCompactSupport hc.smul_right)
      ((ha.continuous.smul (F'.property.1.comp (continuous_const.mul continuous_id)))
        |>.integrable_of_hasCompactSupport hc.smul_right)
      (fun g => (allRel _).smul _)
  have hv (k : s.K) : s.sect τ' (S v) k = s.sect τ' w k := by
    rw [sect, ← hs, he, sect]
    exact congrArg Smooth.val (Rel.eq ht (hk k))
  have eq : S v = w := by
    apply s.sect_injective
    funext x
    obtain ⟨p, k, rfl⟩ := d.factorization x
    rw [sect_emb, sect_emb, hv]
  refine ⟨v, ?_⟩
  change (S v).val = _
  rw [eq]
  exact (s.ind τ').val_smoothing μ ha hc _

include μ in
lemma mem_closure_K (F : s.onK τ) (F' : s.onK τ')
    (hr : ∀ k : s.K, Rel T (F.val k) (F'.val k)) :
    s.encodeK τ' F' ∈ ((s.ind τ').sVal.comp S).range.topologicalClosure :=
  mem_closure d μ ht hs he ((s.restrEquiv τ).symm F) ((s.restrEquiv τ').symm F')
    (fun k => by rw [restrEquiv_symm_apply, restrEquiv_symm_apply]; exact hr k)

variable [IsTopologicalGroup P]

omit [MeasurableSpace G] [BorelSpace G] in
lemma induced_dense (hd : DenseRange T) : DenseRange S := by
  apply (s.ind τ').dense_smooth (S := S.range)
  · rintro g _ ⟨x, rfl⟩
    exact ⟨_, hs g x⟩
  borelize G
  borelize (s.H : Type)
  let := d.compact
  let := d.compact_H
  let A := ((s.ind τ').sVal.comp S).range
  have hc : IsClosed (A.topologicalClosure : Set (s.ind τ')) :=
    A.isClosed_topologicalClosure
  rw [show (s.ind τ').sVal '' (S.range : Set _) = (A : Set (s.ind τ')) from
    (Set.range_comp (s.ind τ').sVal S).symm]
  obtain ⟨L, -, hL⟩ := projection d τ
  obtain ⟨L', surj, hL'⟩ := projection d τ'
  intro y
  change y ∈ A.topologicalClosure
  refine (s.encodeK_dense τ').induction_on y hc fun f => ?_
  obtain ⟨f, rfl⟩ := surj f
  have hd' : DenseRange (fun v => (T v).val) :=
    τ'.denseRange_sVal.comp hd τ'.sVal.continuous
  refine simple_induction (P := fun f => s.encodeK τ' (L' f) ∈ A.topologicalClosure)
    ?_ ?_ ?_ hd' ?_ f
  · exact hc.preimage ((s.encodeK τ').continuous.comp L'.continuous)
  · rw [map_zero, map_zero]; exact Submodule.zero_mem _
  · intro _ _ hf hg
    rw [map_add, map_add]
    exact Submodule.add_mem _ hf hg
  intro φ v
  let g : C(s.K, τ) := ⟨fun x => φ x • v.val, φ.continuous.smul continuous_const⟩
  apply mem_closure_K d Measure.haar ht hs he (L g)
  intro k
  have hi (ρ : HilbRep M) (u : C(s.K, ρ)) : Integrable
      (fun h : s.H => ρ.ρ (s.proj h) (u ((s.incl h)⁻¹ * k))) (haarProb s.H) :=
    (ρ.continuous_ρ_apply (d.proj.comp continuous_subtype_val)
      (u.continuous.comp (d.continuous_incl.inv.mul continuous_const)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hv : Rel T v.val (T v).val := fun _ _ e => e v
  rw [hL, hL']
  exact Rel.integral (hi τ g) (hi τ' _) (fun h => (hv.smul _).act ht _)

omit ht hs he [MeasurableSpace G] [BorelSpace G] in
lemma smoothTo (h : τ.SmoothTo τ') : (s.ind τ).SmoothTo (s.ind τ') := by
  obtain ⟨T, hd, ht⟩ := h
  obtain ⟨S, hs, he⟩ := s.exists_map T ht
  exact ⟨S, induced_dense d ht hs he hd, hs⟩

end IndSpec.Geometry

public theorem proveMap [HasArchInd] [HasLowerRegular] : HasArchMap where
  lowerInd_smoothTo s K _ _ _ _ _ h := (s.lower_regular K).toGeometry.smoothTo h

end OAI.NumberTheory.Langlands
