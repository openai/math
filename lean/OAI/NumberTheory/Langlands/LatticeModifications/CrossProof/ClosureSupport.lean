module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Away
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.SetDictionary
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.SingleHit.FiberDense
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Cut
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # The R-wing really is the graph closure -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open Langlands
open Langlands.AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

local notation "Paths" => pair p k [x, y] [y, x]

def shape (t : Bool) : Set (Paths).Pt :=
  Set.range (ptMap (showWing p k x y t))

local notation "jᵣ" => showWing p k x y true
local notation "S" => shape p k x y

variable {p k x y}

lemma shape_closed (t : Bool) : IsClosed (S t) :=
  wing_closed.universallyClosed.isClosedMap.isClosed_range

lemma shape_field (t : Bool)
    {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (a : Paths (CommAlgCat.of k K)) :
    point a ⊥ ∈ S t ↔ a ∈ Set.range (showWing p k x y t).app := by
  rw [shape, wing_image, QC.Sec.zeroSet_field]
  exact cut t a

omit [Finite E] in
lemma shape_away :
    ptMap (pair.fst p k [x, y] [y, x]) ⁻¹' Set.range (ptMap (away p k x y).ι) = (S false)ᶜ := by
  unfold away
  rw [range_ptMap_onSet, Set.preimage_compl]
  exact congrArg (·ᶜ) (wing_pb p k x y false).range_ptMap.symm

lemma shape_cover (hy : y.rank = 1) : (S false)ᶜ ⊆ S true := by
  intro z
  obtain ⟨K, _, _, _, _, a, rfl⟩ := pointPerfect p z
  rw [Set.mem_compl_iff, shape_field, shape_field, wing_center]
  intro out
  obtain ⟨b, e, h, u⟩ := outside hy false K ((enter p k x y false).app a)
    (by rintro ⟨w, t⟩; apply out; rw [← t]; exact w.2)
  rw [u a rfl]
  exact h

variable (hx : x.rank = 1) (hy : y.rank = 1) (hf : x.factor = y.factor)
  (op : x.down ≠ y.down)
include hx hy hf op

/-- Under the step swap, both away opens agree as opens in path space. -/
lemma shape_swap :
    ptMap (pair.swap p k [x, y] [y, x]) ⁻¹' shape p k y x false = S false := by
  ext z
  obtain ⟨K, _, _, _, _, a, rfl⟩ := pointPerfect p z
  rw [Set.mem_preimage, ptMap_point, shape_field, shape_field, return_support hx hy hf op,
    return_support hy hx hf.symm (Ne.symm op), ← comp_app, pair.swap_fst]
  have e := (pair.isPullback ..).w_app a
  exact (congrArg₂ Eq (congrArg Prod.fst e.symm) (congrArg Prod.snd e.symm)).to_iff

private lemma bad_hit :
    SingleHit p (inner p k x y true) (ptMap jᵣ ⁻¹' S false) := by
  intro K _ _ _ _ a b ha hb e
  rw [Set.mem_preimage, ptMap_point, shape_field, wing_center,
    center_direct hx hy hf (by simp [direct, op]), root_enter, choice_enter] at ha hb
  have u : (enter p k x y true).app ((jᵣ).app a) = (enter ..).app ((jᵣ).app b) := by
    rw [(wing_pb ..).w_app, (wing_pb ..).w_app, e]
  apply (Space.mono_iff_injective jᵣ).mp inferInstance
  refine paths_ext u ?_
  erw [← ha, ← hb, ← root_enter _ true, u, root_enter]

variable [Grass.API]

private lemma curves : FibersPureDim (inner p k x y true) 1 := by
  obtain ⟨V, hV, g, e, pe, _⟩ := inner_presents p k x y true hy
  have hr : V.HasRank 2 := by
    rwa [width_one hx hf (by simp [direct, op])] at hV
  intro K hK T a b q s
  have t := pb.isPullback (Grass.π V 1) q
  let c := t.lift (a ≫ g) b (by rw [Category.assoc, e, s.w])
  have r : IsPullback a c g _ :=
    .of_bot (by rw [show c ≫ _ = b from t.lift_snd .., e]; exact s) (t.lift_fst ..).symm t
  exact (Grass.fibersPureDim_π hr 1 hK t).of_homeo
    ((pe.base r).isHomeomorph.homeomorph _).symm

/-- In pair space over any base change on chain [x] (in particular,
over any mixed approximation), R is the closure of the away open,
i.e., of the interchange graph. -/
lemma shape_closure {B P : Space k} {z : P ⟶ Paths}
    {m : P ⟶ B} {g : B ⟶ chain p k [x]}
    (s : IsPullback z m (stem ..) g) :
    closure (ptMap z ⁻¹' (S false)ᶜ) = ptMap z ⁻¹' S true := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.preimage_mono (shape_cover hy))
      ((shape_closed _).preimage (continuous_ptMap _))) ?_
  have t := pb.isPullback jᵣ z
  have u := t.paste_vert s
  rw [route] at u
  have o := pb.isPullback (outer p k x y true) g
  let a := pb.fst jᵣ z
  let c := o.lift (a ≫ inner p k x y true) (pb.snd jᵣ z ≫ m)
    ((Category.assoc ..).trans u.w)
  have v : IsPullback a c (inner ..) _ :=
    .of_bot (by rw [show c ≫ _ = _ from o.lift_snd ..]; exact u) (o.lift_fst ..).symm o
  have d := ((bad_hit hx hy hf op).base v).dense
    (((shape_closed _).preimage (continuous_ptMap _)).preimage (continuous_ptMap _))
    ((curves hx hy hf op).base v)
  rw [show S true = Set.range (ptMap jᵣ) from rfl, ← t.flip.range_ptMap]
  rintro _ ⟨w, rfl⟩
  exact map_mem_closure (continuous_ptMap _) (d w)
    (fun q h => by rw [Set.mem_preimage, ← t.pt_comm]; exact h)

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
