import OAI.CategoryTheory.GroupoidCoefficients.SquareZeroFactors
import OAI.RepresentationTheory.Graded.ChargeCohomology

/-!
Evaluation on the leading cohomology layer of a marked system.
-/

namespace OAI.RepresentationTheory.Graded.ChargeTruncation

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct Classical

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open Category MonoidalCategory

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {x y z a b : J} {L : SlotSystem J}
  {G : Type} [Group G] {S : DilationGroup G} {X : ChargedSystem.Doubled L S.O}

open OnCohomology OAI.CategoryTheory.GroupoidCoefficients

section

variable {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] {M : Grading ℂ U} {N : Grading ℂ V}

theorem slice_mem (M : Grading ℂ U) (d : ℤ) (x : U) :
    slice M d x ∈ OAI.CategoryTheory.GroupoidCoefficients.diagonal M d := by
  induction x using M.induction with
  | A _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | H i x hx =>
    rw [slice_grade hx]
    split
    next hi => exact region_on hx hi
    next => exact Submodule.zero_mem _

theorem slice_map {l : U →ₗ[ℂ] V} (g : Graded.PreservesDegree M N l) (d : ℤ) (x : U) :
    l (slice M d x) = slice N d (l x) := by
  induction x using M.induction with
  | A => simp only [map_add, *]
  | H _ _ h =>
    rw [slice_grade h, slice_grade (g h)]
    split <;> simp

end

variable [∀ x, Finite (L.slotsAt x)]

structure MarkedChart (s : UnmarkedCoordinates S X) where
  markedRep : CoefficientModule S
  read (x : J) :
    cohomology (X.obj x true) →ₗ[ℂ] (markedRep.productModule (L.slotsAt x)).V
  inducedAction (x : J) :
    InducedAction (cohomologyAction s.boundedSystem x true) (markedRep.productModule (L.slotsAt x)).ρ (read x)
  grade (x : J) :
    Graded.PreservesDegree (cohomologyGrading (X.obj x true).cx) (markedRep.productModule (L.slotsAt x)).L (read x)
  natural {x y : J} {f : x ⟶ y} (hf : Active f) (t) :
    read y (atMap X.toChargedSystem hf true t) =
      sumFibers (L.targetSlot hf) (read x t)
  left {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
      (c : Cuts p q) (t) :
    TensorProduct.map (read a) (s.evaluateUnit b)
      (splitMap X.toChargedSystem c .left t) =
        pullIndices (L.sourceSlot c.fst) (read x t) ⊗ₜ[ℂ] (1 : ℂ)

namespace MarkedChart

variable {s : UnmarkedCoordinates S X} (R : MarkedChart s)
  {p : x ⟶ a} {q : x ⟶ b}

theorem right (c : Cuts p q) (t) :
    TensorProduct.map (s.evaluateUnit a) (R.read b)
      (splitMap X.toChargedSystem c .right t) =
        (1 : ℂ) ⊗ₜ[ℂ] pullIndices (L.sourceSlot c.snd) (R.read x t) := by
  have e : splitMap X.toChargedSystem c .right t =
      TensorProduct.comm ℂ _ _ (splitMap X.toChargedSystem c.flip .left t) :=
    OnCohomology.flip X.toChargedSystem s.evenCohomology c.flip .left t
  rw [e, TensorProduct.map_comm, R.left, TensorProduct.comm_tmul]

def readLayer (x : J) (n : ℕ) :
    cohomologyLayer (X.obj x true).cx n →ₗ[ℂ] ((R.markedRep.diagonalPart n).productModule
        (L.slotsAt x)).V where
  toFun t i :=
    ⟨R.read x t.val i,
      (R.markedRep.productModule_diagonal n).mp (region_map (R.grade x) t.property) i⟩
  map_add' _ _ := funext fun i => Subtype.ext (congrFun (map_add (R.read x) _ _) i)
  map_smul' _ _ := funext fun i => Subtype.ext (congrFun (map_smul (R.read x) _ _) i)

theorem readLayer_eq (x : J) (n : ℕ) (t) :
    R.markedRep.pullPart (L.slotsAt x) n (R.readLayer x n t) = R.read x t.val :=
  rfl

theorem readLayer_chainCompatible (x : J) (n : ℕ) :
    ChainCompatible (cohomologyLayerCx (X.obj x true).cx n)
      ((R.markedRep.diagonalPart n).productModule (L.slotsAt x)).diagonalComplex
      (R.readLayer x n) where
  grade _ _ h :=
    (R.markedRep.pullPart_graded n).reflect (R.markedRep.pullPart_injective n)
      (R.grade x ((cohomologyLayer_into _ _).grade h))
  d t := by
    rw [show (cohomologyLayerCx _ _).d t = 0 from Subtype.ext rfl, map_zero]
    rfl

private theorem pull_mem (x : J) (n : ℕ) (t) :
    R.markedRep.pullPart (L.slotsAt x) n t ∈ OAI.CategoryTheory.GroupoidCoefficients.diagonal (R.markedRep.productModule (L.slotsAt x)).L
      n := by
  rw [← R.markedRep.pullPart_range]; exact ⟨t, rfl⟩

theorem readLayer_inducedAction (x : J) (n : ℕ) :
    InducedAction (cohomologyLayerAct (s.boundedSystem.compatibleAction x true) n)
      ((R.markedRep.diagonalPart n).productModule (L.slotsAt x)).ρ (R.readLayer x n) where
  intertwinesAlong g t := by
    apply R.markedRep.pullPart_injective n
    rw [readLayer_eq, R.markedRep.pullPart_maps n g _, readLayer_eq]
    exact (R.inducedAction x).diag g t.val
  detect t h :=
    Subtype.ext ((R.inducedAction x).detect _ (fun g => by
      have e := congrArg (R.markedRep.pullPart (L.slotsAt x) n) (h g)
      rw [map_zero, readLayer_eq] at e
      exact e))
  lift f h := by
    obtain ⟨t, ht⟩ := (R.inducedAction x).lift _
      (h.map (R.markedRep.pullPart (L.slotsAt x) n))
    refine ⟨⟨_, slice_mem _ n t⟩, fun g => ?_⟩
    apply R.markedRep.pullPart_injective n
    change R.read x (coAct (s.boundedSystem.compatibleAction x true) (1, g) (slice _ n t)) = _
    rw [← slice_act (coCompatibleAction (s.boundedSystem.compatibleAction x true)).compat,
      slice_map (R.grade x)]
    change slice (R.markedRep.productModule (L.slotsAt x)).L _
      (R.read x (cohomologyAction s.boundedSystem x true _ t)) = _
    rw [ht, slice_here (R.pull_mem x n _)]

variable {Y Z : Type} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

section

omit [∀ x, Finite (L.slotsAt x)]

def edge (d : ℤ) : Bool → ℤ
| false => 0
| true => d

theorem edge_within (s : UnmarkedCoordinates S X) (d : ℤ) (x : J) (i : Bool) :
    SupportedIn (cohomologyGrading ((truncateChart s.boundedSystem d).obj x i).cx)
      (fun j => totalDegree j ≤ edge d i) := by
  cases i
  · exact s.low x
  · exact co_within _ _

def AgreesAtTop (s : UnmarkedCoordinates S X) (d : ℤ) (x : J) (i : Bool)
    (t : (truncateChart s.boundedSystem d).obj x i →ₗ[ℂ] Y)
    (v : cohomology (X.obj x i) →ₗ[ℂ] Y) : Prop :=
  ChargeTruncation.AgreesAtTop ((truncateChart s.boundedSystem d).obj x i).cx (edge d i) t
    (v ∘ₗ inducedMap ((inclusion s.boundedSystem d).app x i))

namespace AgreesAtTop
variable {d : ℤ} {i j k : Bool}

theorem post {t v} (h : MarkedChart.AgreesAtTop s d x i (Y := Y) t v)
    (l : Y →ₗ[ℂ] Z) :
    MarkedChart.AgreesAtTop s d x i (l ∘ₗ t) (l ∘ₗ v) :=
  ChargeTruncation.AgreesAtTop.post h l

theorem ext {t v r u}
    (h : MarkedChart.AgreesAtTop s d x true (Y := Y) t v)
    (g : MarkedChart.AgreesAtTop s d x true (Y := Y) r u)
    (e : ∀ c, v c = u c) (m) :
    t m = r m :=
  AgreesAtTop.ext_truncation (C := (X.obj x true).cx) (d := d) h g (fun _ => e _) m

private theorem changeCo {A : Type} [AddCommGroup A] [Module ℂ A]
    {C : Complex ℂ A} {t : A →ₗ[ℂ] Y} {v u : Cohomology C →ₗ[ℂ] Y}
    (h : ChargeTruncation.AgreesAtTop C d t v) (e : ∀ x, v x = u x) :
    ChargeTruncation.AgreesAtTop C d t (u : Cohomology C →ₗ[ℂ] Y) :=
  LinearMap.ext e ▸ h

theorem active {t v} (h : MarkedChart.AgreesAtTop s d y i (Y := Y) t v)
    {f : x ⟶ y} (hf : Active f) :
    MarkedChart.AgreesAtTop s d x i
      (t ∘ₗ chainMap ((truncateChart s.boundedSystem d).map hf i))
      (v ∘ₗ atMap X.toChargedSystem hf i) :=
  changeCo (AgreesAtTop.pre h (chainCompatible_map _)) fun c =>
    congrArg v (OnCohomology.square (inclusion s.boundedSystem d).toHom hf i c)

theorem split {t u v w}
    (h : MarkedChart.AgreesAtTop s d a j (Y := Y) t v)
    (g : MarkedChart.AgreesAtTop s d b k (Y := Z) u w)
    (c : Cuts p q) (n : ChargeSplit i j k) :
    MarkedChart.AgreesAtTop s d x i
      (TensorProduct.map t u ∘ₗ chainMap ((truncateChart s.boundedSystem d).split c n))
      (TensorProduct.map v w ∘ₗ splitMap X.toChargedSystem c n) := by
  unfold MarkedChart.AgreesAtTop
  rw [show edge d i = edge d j + edge d k from by cases n <;> simp [edge]]
  refine changeCo ((AgreesAtTop.tensor h g
    (edge_within s d a j) (edge_within s d b k)).pre
      (chainCompatible_map ((truncateChart s.boundedSystem d).split c n))) (fun m => ?_)
  simp only [LinearMap.comp_apply]
  rw [← TensorProduct.map_map]
  exact congrArg (TensorProduct.map v w)
    (OnCohomology.squareFork (inclusion s.boundedSystem d).toHom c n m)

theorem evaluateUnit (d : ℤ) (r : ℂ →ₗ[ℂ] Y)
    (t : X.obj x false →ₗ[ℂ] Y)
    (h : ∀ φ, t (s.coordinateMap x φ) = r (ev 1 φ)) :
    MarkedChart.AgreesAtTop s d x false t (r ∘ₗ s.evaluateUnit x) :=
  changeCo (s.evaluateUnit_matches r t h) (fun m =>
    congrArg (r ∘ₗ s.evaluateUnit x) (run_id m).symm)

theorem topClass (s : UnmarkedCoordinates S X) (d : ℤ) (x : J) :
    MarkedChart.AgreesAtTop s d x true
      ((cohomologyLayer (X.obj x true).cx d).subtype ∘ₗ ChargeTruncation.topClass _ d)
      LinearMap.id :=
  AgreesAtTop.of_topClass _ _

end AgreesAtTop

end

/-! ## Total leading coefficient -/

def total (x : J) (d : ℤ) :
    (truncateChart s.boundedSystem d).obj x true →ₗ[ℂ] (R.markedRep.productModule
        (L.slotsAt x)).V :=
  R.read x ∘ₗ (cohomologyLayer (X.obj x true).cx d).subtype ∘ₗ topClass _ d

theorem same (x : J) (d : ℤ) :
    MarkedChart.AgreesAtTop s d x true (R.total x d) (R.read x) :=
  (AgreesAtTop.topClass s d x).post (R.read x)

theorem total_natural (d : ℤ) {f : x ⟶ y} (hf : Active f) (m) :
    R.total y d (chainMap ((truncateChart s.boundedSystem d).map hf true) m) =
      sumFibers (L.targetSlot hf) (R.total x d m) :=
  ((R.same y d).active hf).ext
    ((R.same x d).post (sumFibers (L.targetSlot hf))) (R.natural hf) m

theorem total_left (d : ℤ) (c : Cuts p q)
    (r : ℂ →ₗ[ℂ] Y) (t : X.obj b false →ₗ[ℂ] Y)
    (h : ∀ φ, t (s.coordinateMap b φ) = r (ev 1 φ)) (m) :
    TensorProduct.map (R.total a d) t
      (chainMap ((truncateChart s.boundedSystem d).split c .left) m) =
        pullIndices (L.sourceSlot c.fst) (R.total x d m) ⊗ₜ[ℂ] r 1 := by
  refine ((R.same a d).split (AgreesAtTop.evaluateUnit d r t h) c .left).ext
    ((R.same x d).post ((TensorProduct.mk ℂ _ Y).flip (r 1) ∘ₗ pullIndices (L.sourceSlot c.fst)))
    (fun k => ?_) m
  have e := congrArg (TensorProduct.map LinearMap.id r) (R.left c k)
  rw [TensorProduct.map_map, TensorProduct.map_tmul] at e
  exact e

theorem total_right (d : ℤ) (c : Cuts p q)
    (r : ℂ →ₗ[ℂ] Y) (t : X.obj a false →ₗ[ℂ] Y)
    (h : ∀ φ, t (s.coordinateMap a φ) = r (ev 1 φ)) (m) :
    TensorProduct.map t (R.total b d)
      (chainMap ((truncateChart s.boundedSystem d).split c .right) m) =
        r 1 ⊗ₜ[ℂ] pullIndices (L.sourceSlot c.snd) (R.total x d m) := by
  refine ((AgreesAtTop.evaluateUnit d r t h).split (R.same b d) c .right).ext
    ((R.same x d).post (TensorProduct.mk ℂ Y _ (r 1) ∘ₗ pullIndices (L.sourceSlot c.snd)))
    (fun k => ?_) m
  have e := congrArg (TensorProduct.map r LinearMap.id) (R.right c k)
  rw [TensorProduct.map_map, TensorProduct.map_tmul] at e
  exact e

/-! ## Leading coefficient in the correct part -/

def leadingMap (x : J) (n : ℕ) :
    (truncateChart s.boundedSystem n).obj x true →ₗ[ℂ] ((R.markedRep.diagonalPart n).productModule
        (L.slotsAt x)).V :=
  R.readLayer x n ∘ₗ topClass _ n

theorem leadingMap_eq (x : J) (n : ℕ) (m) :
    R.markedRep.pullPart (L.slotsAt x) n (R.leadingMap x n m) =
      R.total x n m := rfl

theorem leadingMap_chainCompatible (x : J) (n : ℕ) :
    ChainCompatible ((truncateChart s.boundedSystem n).obj x true).cx
      ((R.markedRep.diagonalPart n).productModule (L.slotsAt x)).diagonalComplex
        (R.leadingMap x n) :=
  (R.readLayer_chainCompatible x n).comp (topClass_chainCompatible _ _)

theorem leadingMap_intertwinesAlong (x : J) (n : ℕ) :
    IntertwinesAlong (groupDiagonal (L.slotsAt x → G)) ((truncateChart s.boundedSystem n).act x
        true)
      ((R.markedRep.diagonalPart n).productModule (L.slotsAt x)).ρ (R.leadingMap x n) :=
  fun g m =>
    (congrArg (R.readLayer x n)
      (topClass_maps (s.boundedSystem.compatibleAction x true) n (g, g) m)).trans
        ((R.readLayer_inducedAction x n).diag g _)

theorem leadingMap_natural (n : ℕ) {f : x ⟶ y} (hf : Active f) (m) :
    R.leadingMap y n (chainMap ((truncateChart s.boundedSystem n).map hf true) m) =
      sumFibers (L.targetSlot hf) (R.leadingMap x n m) := by
  apply R.markedRep.pullPart_injective n
  rw [leadingMap_eq, total_natural]
  exact funext fun i =>
    (sumFibers_linear (L.targetSlot hf) (R.markedRep.includePart n) (R.leadingMap x n m) i).symm

private def span (y : Y) : ℂ →ₗ[ℂ] Y :=
  LinearMap.id.smulRight y

private theorem span_one (y : Y) : span y 1 = y :=
  one_smul ℂ _

private theorem id_inj :
    Function.Injective (LinearMap.id : Y →ₗ[ℂ] Y) :=
  Function.injective_id

theorem leadingMap_left (n : ℕ) (c : Cuts p q)
    (y : Y) (t : X.obj b false →ₗ[ℂ] Y)
    (h : ∀ φ, t (s.coordinateMap b φ) = ev 1 φ • y) (m) :
    TensorProduct.map (R.leadingMap a n) t
      (chainMap ((truncateChart s.boundedSystem n).split c .left) m) =
        pullIndices (L.sourceSlot c.fst) (R.leadingMap x n m) ⊗ₜ[ℂ] y := by
  apply tensor_inj (R.markedRep.pullPart_injective n) id_inj
  erw [TensorProduct.map_map, TensorProduct.map_tmul]
  have e := R.total_left n c (span y) t h m
  rw [span_one] at e
  exact e

theorem leadingMap_right (n : ℕ) (c : Cuts p q)
    (y : Y) (t : X.obj a false →ₗ[ℂ] Y)
    (h : ∀ φ, t (s.coordinateMap a φ) = ev 1 φ • y) (m) :
    TensorProduct.map t (R.leadingMap b n)
      (chainMap ((truncateChart s.boundedSystem n).split c .right) m) =
        y ⊗ₜ[ℂ] pullIndices (L.sourceSlot c.snd) (R.leadingMap x n m) := by
  apply tensor_inj id_inj (R.markedRep.pullPart_injective n)
  erw [TensorProduct.map_map, TensorProduct.map_tmul]
  have e := R.total_right n c (span y) t h m
  rw [span_one] at e
  exact e

end MarkedChart

end

end OAI.RepresentationTheory.Graded.ChargeTruncation
