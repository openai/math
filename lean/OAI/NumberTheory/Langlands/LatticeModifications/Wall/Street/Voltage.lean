module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Keyed.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Grid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Compass
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Parcel
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-!
# From fundamental-domain gauges to power
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open MulOpposite Plaques

private lemma sector {D : Setting R} (d : D.Compass) (U : Subgroup R.JAll) (le : U ≤ R.JBox)
    (cl : IsClopen (U : Set R.JAll)) :
    ∃ Z, IsClopen Z ∧ Fixed U Z ∧ Independent ((R.JBox : Set R.JAll) \ U) Z ∧
      flood R.JBox Z = Set.univ ∧ ∀ x, d.north x ∈ Z := by
  let Z := d.aim ⁻¹' (U : Set R.JAll)
  have north x : d.north x ∈ Z := by
    change d.aim _ ∈ U
    rw [d.aim_north]
    exact U.one_mem
  refine ⟨Z, cl.preimage d.continuous, ?_, ?_, ?_, north⟩
  · intro j hj
    ext x
    change d.aim (op j • x) ∈ U ↔ d.aim x ∈ U
    rw [d.smul x j (le hj), U.mul_mem_cancel_right hj]
  · intro j hj
    refine Set.disjoint_left.mpr fun x h h' => hj.2 ?_
    change d.aim (op j • x) ∈ U at h'
    rw [d.smul x j hj.1, U.mul_mem_cancel_left h] at h'
    exact h'
  · exact Set.eq_univ_of_forall fun x => ⟨_, R.JBox.inv_mem (d.mem x), north x⟩

lemma power [R.Valid] [ChartedAPI R.k] {A : Ordnance S} (key : A.Keyed)
    (d : A.D.Compass) (i : R.I) :
    Power A i d.aim := by
  intro k n
  obtain ⟨m,key⟩ := key
  obtain ⟨q,h,hk,_,hm⟩ :=
    ((Eon.high_valid S 0).and (Eon.high_large (k+n+m))).exists
  have box : R.keystone q.t ≤ R.JBox := fun _ h i _ =>
    (J.mem_congruence.mp (h i trivial)).1
  obtain ⟨Z,cl,fix,ind,flood,north⟩ := sector d _ box (by
    have o := (R.isCO_keystone q.t).isOpen
    exact ⟨(R.keystone q.t).isClosed_of_isOpen o,o⟩)
  obtain ⟨X,xl,r⟩ := key i q h (by omega) Z cl fix ind flood
  refine ⟨X,(show n ≤ q.l by omega).trans xl, ?_⟩
  intro Y hy f lit
  have dns : DenseRange (fun x : Y R.home => point x ⊥) := by
    apply dense_iff_inter_open.mpr
    intro U ho hn
    obtain ⟨x,hx⟩ := hy.exists_ratPt ho.isLocallyClosed hn
    exact ⟨_, hx, x, rfl⟩
  obtain ⟨g,hg⟩ := r Y hy.reduced dns f (by
    intro y
    obtain ⟨b,l,w,e⟩ := lit y
    rw [← e]
    exact ⟨b,w,(X.r.base b.inspector l).symm⟩)
  obtain ⟨m,hm⟩ := extract h i (k := k) (by exact_mod_cast (show k ≤ q.t by omega))
  refine ⟨g ≫ m, fun y b l w e => ?_⟩
  have w' := (w.shift_iff _).mpr (d.mem l)
  have badge := hg y _ _ (north l) w' (by
    rw [Badge.smul_inspector, X.r.shift, Setting.Compass.north,
      MulOpposite.op_inv, smul_inv_smul]
    exact e.symm)
  obtain ⟨v,vv⟩ := w' i
  exact ⟨v,vv,hm _ _ badge v vv⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
