module

public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.Op.Expansion.Haul
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
public import OAI.NumberTheory.Langlands.LatticeModifications.TileFlag
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.SplitSlices
public import OAI.NumberTheory.Langlands.AG.FlagExpansion

/-!
# Lattice modifications along the split flags

At a flag obtained from the split residue, determine the modifications
in the flag path. Works directly over perfect test rings, with
rank-one summands that needn't have generators.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG FlagShape
namespace Fix
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  {A : CommAlgCat.{0} k} [PerfectRing A p]
  (L : Lines p n E A) (e : E)
  {m : ℕ} {r : Fin m → ℕ}

def splitFlag (l : Level r (Fin n)) : FlagPoint A (split 0 L e).Red r :=
  (latSpace.flags e (splitMap_pt 0 L).symm).symm
    ((splitSlices p k 0 e).fp l L.pt)

lemma splitFlag_apply (l : Level r (Fin n)) :
    latSpace.flags e (splitMap_pt 0 L).symm (splitFlag L e l) =
      (splitSlices p k 0 e).fp l L.pt :=
  Equiv.apply_symm_apply ..

lemma splitFlag_project (l : Level r (Fin n)) (i) :
    (splitFlag L e l).project i =
      Lat.redPoint _ _ (Slices.before l i).2 := by
  apply QuotientPoint.ext
  refine Submodule.ext fun v => ?_
  refine (latSpace.mem_flags e (splitMap_pt 0 L).symm (splitFlag L e l) v i).symm.trans ?_
  rw [splitFlag_apply]
  refine (Slices.mem_pt ..).trans ?_
  exact (weightProj_kernel 0 e (L:=L) rfl _ _ _).symm

lemma shrink_modify_splitFlag (l : Level r (Fin n)) (i) (d : ℤ)
    (D : E → Fin n → ℤ)
    (h : ∀ j, D e j = d + if (l.level j).val < i.val then 1 else 0) :
    shrinkBy d ((split 0 L e).modify ((splitFlag L e l).project i)) = split D L e := by
  rw [splitFlag_project]
  let M (j) := shrinkBy (if (l.level j).val < i.val then 1 else 0) (L (e,j))
  unfold split
  rw [Lat.modify_diag _ _ _ M,Lat.shrink_diag]
  · refine congrArg Lat.diag (funext fun j => ?_)
    rw [twistLines,h,shrinkBy_add]
  · intro j
    rw [twistLines_zero]
    simp only [Slices.before,M, Finset.mem_filter,Finset.mem_univ,true_and]
    split
    · rfl
    · exact shrinkBy_zero _

open Mosaic
variable {w : List (Step n E)} (a : Mosaic w)

def splitFlags (l : a.Levels) : a.LFlags (split 0 L) :=
  fun b => splitFlag L _ (l b)

lemma splitFlags_chain (l : a.Levels) :
    toChain (splitFlags L a l) = splitChain L (a.idxs l) := by
  have h := assembled_toChain (splitFlags L a l)
  apply Chain.placements_injective
  funext v e
  refine a.vertex_cases (P := fun e v => (toChain (splitFlags L a l)).placements v e =
    (split ((a.idxs l).depth v.val) L e).sub) ?_ ?_ e v
  · intro e v hv
    rw [h.boundary _ _ hv,Lats.sub,Lat.shift_sub]
    apply congrArg Lat.sub
    rw [split_zero,Lat.shrink_diag]
    refine congrArg Lat.diag (funext fun j => ?_)
    exact congrArg (fun d => shrinkBy d (L (e,j)))
      (a.boundary_exp l (a.idxs l).depth_spec _ _ hv j).symm
  · intro b hb v
    let c : a.Block := ⟨b,hb⟩
    refine (h.vertex c v).trans ?_
    change (Lat.inverts_p ..).shift _ ((split 0 L _).modify
      ((splitFlag L _ (l c)).project _)).sub = _
    rw [Lat.shift_sub]
    exact congrArg Lat.sub (shrink_modify_splitFlag L _ (l c) v _ _ fun j => by
      have hd := (a.idxs l).depth_spec
      have h' := a.vertex_exp l hd c v j
      rw [a.boundary_exp l hd _ _ (a.boundary_start c.property)] at h'
      exact h')

end Fix

namespace Fix
open Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  [BM (Space k)] [Biv (Space k)] [ChowModelAPI k]
  [ChainOrientation p k n E] [CorrMatrix p k n E] [PairProper p k n E]
  [ChainOrientationLaws p k n E] [ProperCancel (Space k)]
  {K : Type 1} [Field K]
  {φ : A (torus p k n E) →+* K} {ι : Frac n E ℚ →+* K}
  {u v : List (Step n E)}

/-- Localization once we know the split family expansion through
a perfect equivalence. -/
lemma LocFormula.pivot (H : LocFormula φ ι)
    {X Y : Space k} [Zariski X] [Zariski Y]
    {f : X ⟶ latSpace p k n E}
    {α : Op f} {m : ℤ} (ha : α.HasDegree m)
    {i : X ⟶ pair p k u v} (pi : BProper i)
    (hi : i ≫ pair.fst .. ≫ chain.src .. = f)
    {g : Y ⟶ latSpace p k n E} (rg : BRep g)
    {r : X ⟶ Y} (pe : PerfectEquiv p r) (w : r ≫ g = f)
    {Y' : Space k} {h : Y' ⟶ Y} {g' : Y' ⟶ torus p k n E}
    (Q : IsPullback h g' g (input p k n E))
    {I : Type} [Fintype I] {s : I → (torus p k n E ⟶ Y')}
    {e : ∀ j, s j ≫ g' = 𝟙 _} {c : I → K}
    (hex : Op.Expansion φ ((α.post r w).base Q) s e c)
    (x : I → Idxs u) (y : I → Idxs v)
    (pts : ∀ (R : CommAlgCat.{0} k) [PerfectRing R p] (L : Lines p n E R) (j : I),
      ∃ t : X R, r.app t = h.app ((s j).app L.pt) ∧
        (i ≫ pair.fst ..).app t = (splitChain L (x j)).pt ∧
        (i ≫ pair.snd ..).app t = (splitChain L (y j)).pt)
    (a : Idxs u) (b : Idxs v) :
    ι (Corr.loc (Corr.ofOp i hi α) b a) =
      ι (total (z ℚ) b) * ∑ j, if x j = a ∧ y j = b then c j else 0 := by
  obtain ⟨X',l,f',P⟩ := obtain_pb f (input p k n E)
  choose s' e' z using show ∀ j, ∃ s' : torus p k n E ⟶ X',
      s' ≫ f' = 𝟙 _ ∧ s' ≫ l ≫ r = s j ≫ h by
    intro j
    obtain ⟨t,ht⟩ := (pe.hom _).surjective (s j ≫ h)
    change t ≫ r = _ at ht
    have tf : t ≫ f = 𝟙 _ ≫ input p k n E := by
      rw [← w, ← Category.assoc, ht,Category.assoc,Q.w,← Category.assoc,e]
    obtain ⟨s',hs',e'⟩ := P.exists_lift _ _ tf
    exact ⟨s',e',by rw [← Category.assoc,hs',ht]⟩

  refine H.loc_ofOp ha pi hi (e := e') (hex.haul_base pe.bequiv rg w P Q z) x y ?_ ?_ a b
  all_goals
    intro j
    apply PerfectLocal.hom_ext p
    intro R _ t
    obtain ⟨L,rfl⟩ := Lats.pt_bijective.2 t
    obtain ⟨b,hb,ex,ey⟩ := pts R L j
    have eb : l.app ((s' j).app L.pt) = b := (pe R).1
      ((congrArg (fun m : torus p k n E ⟶ Y => m.app L.pt) (z j)).trans hb.symm)
    rw [fixedChain_pt, comp_app, comp_app, eb]
    assumption

end Fix

end OAI.NumberTheory.Langlands.LatticeModifications
