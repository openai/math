module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brine
public import OAI.Topology.Langlands.CompactOpen
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SceneContinuous

/-!
Two stabilizers of a well: full depth, and positive depth.

Both compact open. For compactness it suffices that if a
marked center returns near itself through *some* positive depth,
the shift of its string is bounded.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

open Topology.Langlands

open Wall Filter _root_.Topology

section

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

attribute [local instance] Scene.stringAction

private def rind (x : C.Strings) (cut : ℝ → Prop)
    (ne : ∃ t, cut t) : Subgroup R.JAll where
  carrier := {j | ∃ t, cut t ∧ C.Near (.const t) (j • x) x}
  one_mem' := by
    obtain ⟨t,h⟩ := ne
    exact ⟨t,h,by rw [one_smul]⟩
  mul_mem' := by
    rintro j k ⟨t,ht,xj⟩ ⟨u,hu,xk⟩
    refine ⟨min t u, by rcases le_total t u with e|e <;> simp [*], ?_⟩
    rw [mul_smul]
    exact ((xk.smul j).mono fun _ _ => min_le_right ..).trans
      (xj.mono fun _ _ => min_le_left ..)
  inv_mem' := by
    rintro j ⟨t,ht,xj⟩
    exact ⟨t,ht,by simpa only [inv_smul_smul] using xj.symm.smul j⁻¹⟩

private lemma rind_open (x : C.Strings) (cut : ℝ → Prop) (ne : ∃ t, cut t) :
    IsOpen (rind x cut ne : Set R.JAll) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  obtain ⟨t,h⟩ := ne
  filter_upwards [C.eventually_near_one (.const t) x] with j hj
  exact ⟨t,h,hj.symm⟩

end

attribute [local instance 2000] Rise.sceneSMul

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q}
  {g : Rise l Unit} {z : g.Tags}

private lemma rind_isCO (x : (g.scene g.base z).Strings)
    (cut : ℝ → Prop) (ne : ∃ t, cut t) (pos : ∀ t, cut t → 0 < t) :
    IsCO (rind x cut ne) := by
  have o := rind_open x cut ne
  refine ⟨?_,o⟩
  obtain ⟨m,b⟩ := (x ()).exists_bounded
  obtain ⟨K,hK,trap⟩ := l.shifts_compact m m
  apply (isCompact_univ_pi fun _ : Unit => hK).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ o)
  rintro j ⟨t,ht,n⟩ _ _
  exact trap (q := g.solo z) (s := false) b
    (((n ()).bounded_iff (.const (by exact_mod_cast q.property.one_le) (pos _ ht))).mpr b)

theorem rinds (x : (g.scene g.base z).Strings) {t : ℝ} (ht : 0 < t) :
    ∃ K B : Subgroup (l.roster Unit).JAll,
      IsCO K ∧ IsCO B ∧ K ≤ B ∧
      (∀ j ∈ K, (g.scene g.base z).Near (.const t) (j • x) x) ∧
      ((B : Set (l.roster Unit).JAll) = {j | ∃ s : ℝ, 0 < s ∧
        (g.scene g.base z).Near (.const s) (j • x) x}) := by
  refine ⟨_, _, rind_isCO x (· = t) ⟨_,rfl⟩ (by rintro _ rfl; exact ht),
    rind_isCO x (0 < ·) ⟨_,ht⟩ (fun _ => id), ?_, ?_, rfl⟩
  · rintro j ⟨_,rfl,h⟩; exact ⟨_,ht,h⟩
  · rintro j ⟨_,rfl,h⟩; exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
