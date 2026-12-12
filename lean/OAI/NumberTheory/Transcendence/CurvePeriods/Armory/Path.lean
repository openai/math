module

public import OAI.NumberTheory.Transcendence.Arc.Cyclic
public import OAI.NumberTheory.Transcendence.Arc.RouteAvailable
public import OAI.NumberTheory.Transcendence.CurvePeriods.Armory.ArcPrimitives
public import OAI.NumberTheory.Transcendence.Curves.CaptureSpec
import OAI.NumberTheory.Approximation.Weak
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Arms from path frames

This proves that arms with the arc property suffice as primitives
for sharp approximation. Take loop frames on a cover (the loop capture
theorem says this suffices); allow a larger number field for indexing
the comparisons. Weak approximation for this field lets us realize
the transitions for all the required embeddings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith

lemma Arith.RootI.denseRange_embedding_pi {K : Type*} [Field K] [NumberField K] (i : RootI K) :
    DenseRange (fun x v => i.embedding v x) := by
  let e (v : InfinitePlace K) := (Place.inf v).completionEquiv.symm.trans (i.equiv v)
  have h := Approximation.Weak.HodgeWeakApproximation.weak_approximation K
    (fun v : InfinitePlace K => (Place.inf v).abv) (fun v => (Place.inf v).isNontrivial)
    (fun v w hne h => hne (Place.inf.inj (((Place.inf v).isEquiv_iff_eq (Place.inf w)).mp h)))
  have hs : Function.Surjective (fun x : ∀ v : InfinitePlace K, (Place.inf v).abv.Completion =>
      fun v => e v (x v)) :=
    fun z => ⟨fun v => (e v).symm (z v), funext fun _ => RingEquiv.apply_symm_apply ..⟩
  have he (v : InfinitePlace K) : Isometry (e v) :=
    (i.isometry_equiv v).comp (Isometry.of_dist_eq fun _ _ => rfl)
  exact hs.denseRange.comp h (continuous_pi fun v => (he v).continuous.comp (continuous_apply v))

namespace CurvePeriods

open Arc Curves Matrix KaehlerDifferential

variable {α : Type}

section

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {K : Type} [Field K] [NumberField K]

/-- Loop frames at every embedding. -/
structure LoopFrames (A : Cover L) (α : Type) where
  x : Sol (RingHom.id k) A
  b : ∀ ι : k →+* ℂ, PathBasis (A.Pt ι) α
  ω : α → Ω[A⁄k]
  basis : IsFormBasis ω

namespace LoopFrames

variable (F : LoopFrames A α) (n : ℕ) (i : RootI K) (f : k →+* K)

def family : Family A α (InfinitePlace K) where
  H := K
  f := f
  σ := i.embedding
  ι v := (i.embedding v).comp f
  restrict _ _ := rfl
  dense := i.denseRange_embedding_pi
  ω := F.ω
  basis := F.basis
  b _ := F.b _
  a := F.x

variable [Finite α] [DecidableEq α]

def cmp (ι : k →+* ℂ) := (F.b ι).compGL F.ω n (F.x.extend ι) (F.x.extend ι)

abbrev Loop (v) :=
  πpath (F.x.extend ((F.family i f).ι v)) (F.x.extend _)

open scoped Classical in
def orient (v : InfinitePlace K) (σ : qbar →+* ℂ) (m : ℕ) [NeZero m] : Sheet (Word α n) m :=
  if RootI.Good σ then
    (F.family i f).o n v (i.move v σ) (galOfEmbedding σ) F.x m
  else 1

variable [ProGalois]

lemma orient_fixed (v) (σ : qbar →+* ℂ) (m : ℕ) [NeZero m] :
    (F.orient n i f v σ m).val *ᵥ (fun w => (nilVec α n w : ZMod m)) =
      fun w => (nilVec α n w : ZMod m) := by
  rw [orient]
  split
  next h =>
    refine (F.family i f).o_fixed _ _ _ _ ?_ m
    intro r
    change liftGQ _ (i.embedQ v (f r) : ℂ) = i.embedding _ (f r)
    rw [← coe_galRes, galRes_liftGQ, coe_galOfEmbedding, i.embedding_move_apply v h]
  next => simp

variable [NumberField k]

lemma orient_high (v) (m : ℕ) [NeZero m] :
    F.orient n i f v (algebraMap qbar ℂ) m = 1 := by
  rw [orient, ite_eq_left RootI.good_algebraMap, galOfEmbedding_algebraMap, i.move_algebraMap,
    Family.o]
  have hx := F.x.algebraic_extend ((F.family i f).ι v)
  rw [show (F.family i f).a = F.x from rfl]
  rw [← PathBasis.galMatrix_ext _ _ _ hx hx (.one _) (.one _) (by simp),
    PathBasis.galMatrix_one, map_one]

variable [Curves.Perfect] [CurveTopo]

def arm : Arm K (Word α n) where
  cmp := .ofUnit (fun v => ((F.family i f).p n v F.x).val) (fun _ => Units.isUnit _)
  grade := revLen
  tri v := (F.family i f).p_tri n v F.x
  loop v := Set.range (fun q : F.Loop i f v => ((F.family i f).transport n v q).val)
  loop_tri := by
    rintro v _ ⟨q, rfl⟩
    exact (F.family i f).transport_tri q n
  loop_inv := by
    rintro v _ ⟨q, rfl⟩
    exact ⟨q.symm, by simp⟩
  orient v σ m _ := (F.orient n i f v σ m).val
  orient_unit _ _ _ _ := Units.isUnit _
  orient_high v m _ := by rw [F.orient_high]; rfl
  units := {nilVec α n}
  fixed ha v := (Set.mem_singleton_iff.mp ha) ▸ (F.family i f).p_fixed n v
  orient_fixed ha v σ m _ := (Set.mem_singleton_iff.mp ha) ▸ F.orient_fixed n i f v σ m
  span v := by
    apply top_unique
    rw [← (F.family i f).span n v (F.x.extend _) (F.x.extend _)]
    apply Submodule.span_mono
    rintro _ ⟨q, rfl⟩
    refine ⟨[((F.family i f).transport n v q).val], ?_, _, rfl, ?_⟩
    · intro g hg
      rw [List.mem_singleton.mp hg]
      exact ⟨q, rfl⟩
    · simp

variable (v : InfinitePlace K)

lemma arm_cmp :
    (F.arm n i f).cmp.mat v = (F.cmp n ((i.embedding v).comp f)).val := rfl

lemma reads {τ : GQ} (h : RootI.Good (emb τ)) :
    (F.family i f).Reads v (i.move v (emb τ)) τ F.x ((F.arm n i f).endpoint i v) where
  period := Units.ext rfl
  orient m _ := by
    apply Units.ext
    change (F.orient n i f v (emb τ) m).val = _
    have e : galOfEmbedding (emb τ) = τ := galOfEmbedding.apply_symm_apply τ
    rw [orient, ite_eq_left h, e]

open Cover Continuation

omit [ProGalois] [Curves.Perfect] [CurveTopo] in
private lemma fixed_image (τ : GK (Arm.embedded i v)) (x : K) :
    emb τ (i.embedQ v x) = i.embedding v x :=
  congrArg Subtype.val (τ.property ⟨_, (show (i.embedQ v x : ℂ) ∈ Arm.embedded i v from ⟨x,rfl⟩)⟩)

def route (γ : ∀ w, F.Loop i f w) :
    (F.family i f).Route
      ((F.arm n i f).transition i v ((F.family i f).transport n v (γ v))) where
  x := F.x
  y := F.x
  γ := γ
  r := i.embedQ v
  mem x := ⟨x, rfl⟩
  delta := (sub_self _).symm
  grade := rfl
  low τ := i.move v (emb τ)
  commute h x := (i.embedding_move_apply v h x).symm
  high := v
  valid τ := by
    change emb τ RootI.QI = _
    have ht := fixed_image i v (show GK (Arm.embedded i v) from τ) i.val
    exact (congrArg (emb τ) (i.embedQ_val v).symm).trans (ht.trans (i.embedding_val v))
  low_gk τ := by rw [RootI.move,
    show (emb τ).comp (i.embedQ v) = i.embedding v from RingHom.ext (fixed_image i v τ),
    i.mk_embedding v]
  src h := F.reads n i f v h
  dst h := F.reads n i f v h
  target := rfl
  moves _ q := ⟨q, rfl⟩

theorem primitive [FrameSheets] [WindowKit]
    (hT : HasTransferQual) (hc : ContinuationClaim) :
    ArcPrimitives.mem i (F.arm n i f) := by
  classical
  rintro v g ⟨q, hq⟩
  let γ : ∀ w, F.Loop i f w := Function.update (fun _ => .refl _) v q
  have hv : γ v = q := Function.update_self ..
  have hg : g = (F.family i f).transport n v (γ v) := by rw [hv]; exact Units.ext hq.symm
  rw [hg]
  exact (F.route n i f v γ).available hT hc

end LoopFrames
end

open Cover Continuation
variable [ProGalois] [Curves.Perfect] [CurveTopo] [FrameSheets] [WindowKit]

variable {k : IntermediateField ℚ ℂ} [NumberField k] {L : Line k} {A : Cover L}
    [Finite α] [DecidableEq α]

lemma LoopFrames.generates (hT : HasTransferQual) (hc : ContinuationClaim)
    (F : LoopFrames A α) (n : ℕ) (a b) :
    Generates ArcPrimitives ((F.cmp n (algebraMap k ℂ)).val a b) := by
  refine ⟨k, inferInstance, fun K _ _ i v f hf =>
    ⟨_, _, _, F.arm n i f, F.primitive n i f hT hc, ?_⟩⟩
  have hf' : (i.embedding v).comp f = algebraMap k ℂ := RingHom.ext hf
  rw [← hf', ← F.arm_cmp]
  exact Comparison.entry_mem _ i v a b

theorem ArcPrimitivesGenerate.assemblyStep [CurveConn] [FreeCurve] [LoopCapture]
    (hT : HasTransferQual) (hc : ContinuationClaim) :
    ArcPrimitivesGenerate := by
  classical
  apply LoopCapture.lower ⊥
  intro k _ _ _ L _ A ha α _ _ F he n _
  have := ha.connected
  let b := Function.update (fun ι => (F.basis.pathBasis ι).some) (algebraMap k ℂ) F.b
  let G : LoopFrames A α := ⟨F.x, b, F.ω, F.basis⟩
  have hb : G.b (algebraMap k ℂ) = F.b := by simp [G, b]
  have hp : (F.vertex n).P = G.cmp n (algebraMap k ℂ) := by
    rw [PathFrame.vertex_P, PathFrame.yc, ← he, LoopFrames.cmp, hb]
  rw [hp, Groups.matrixField_le_iff]
  exact fun i j => IntermediateField.subset_adjoin _ _ (G.generates hT hc n i j)

end CurvePeriods
end OAI.NumberTheory.Transcendence
