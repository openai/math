module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Mill
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.Relations
public import OAI.NumberTheory.Langlands.AG.FlatCycles
import OAI.NumberTheory.Langlands.AG.ChowLocalization
import OAI.NumberTheory.Langlands.AG.Carries
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# The Chow generator-counting input
-/

public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof

open Langlands
open Langlands.AG
open Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] {X D : Space k} {lo hi : ℤ}

private lemma empty [Good X] [CycleAPI k] (f : X ⟶ D)
    (e : IsEmpty X.Pt) : Flourishes f lo hi 0 := by
  have : Subsingleton (CH X) := by
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := Cy.classMap_surjective X x
    obtain ⟨b,rfl⟩ := Cy.classMap_surjective X y
    exact congrArg _ (Finsupp.ext fun i => isEmptyElim i)
  exact Flourishes.zero

private def Part (f : X ⟶ D) (lo hi : ℤ) (T : Set X.Pt) (n : ℕ) : Prop :=
  ∀ [Good (locus T)], Flourishes (incl T ≫ f) lo hi n

variable [Orientation k] [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]
  {f : X ⟶ D}

private lemma step {T U : Set X.Pt} {n r : ℕ} (hu : IsOpen U)
    (left : Part f lo hi (T ∩ Uᶜ) n) (right : Part f lo hi (T ∩ U) r) :
    Part f lo hi T (n+r) := by
  intro _
  have a := sub_pb T Uᶜ
  have b := sub_pb T U
  have o : OpenImm (incl U) := openImm_onSet hu
  have pg := (locus.proper hu.isClosed_compl).base a.flip
  have fj := o.bsmooth.flat.base b.flip
  have := pg.rep.source
  have := fj.rep.source
  have := a.mono_fst_of_mono
  have := b.mono_fst_of_mono
  apply Flourishes.loc pg fj.degree (flat_surjective fj)
  · intro x
    refine (ch_localization fj pg (injective_ptMap _) ?_ x).mp
    rw [a.range_ptMap, b.range_ptMap]
    simp only [incl, range_ptMap_onSet, Set.preimage_compl]
  · rw [← Category.assoc, sub_incl]
    exact left
  · rw [← Category.assoc, sub_incl]
    exact right

/-- Peel cells in order; `T` is the locus still to be handled. -/
private lemma peel {I : Type} [LinearOrder I] {n : I → ℕ}
    (U S : I → Set X.Pt) (op : ∀ i, IsOpen (U i))
    (cells : ∀ i, Part f lo hi (S i) (n i)) (s : Finset I) (T : Set X.Pt)
    (cov : ∀ x ∈ T, ∃ i ∈ s, x ∈ U i)
    (first : ∀ i ∈ s, ∀ x, x ∈ S i ↔
      (x ∈ T ∧ x ∈ U i) ∧ ∀ j ∈ s, j < i → x ∉ U j) :
    Part f lo hi T (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on_min generalizing T with
  | empty =>
    rw [Finset.sum_empty]
    intro _
    refine empty _ ⟨fun x => ?_⟩
    obtain ⟨i,h,_⟩ := cov _ (locus.mem x)
    simp at h
  | insert i s min ih =>
    rw [Finset.sum_insert (show i ∉ s from fun h => lt_irrefl i (min i h)), add_comm]
    apply step (op i)
    · apply ih
      · rintro x ⟨xt,xi⟩
        obtain ⟨j,h,xj⟩ := cov x xt
        rcases Finset.mem_insert.mp h with rfl|hj
        · exact (xi xj).elim
        · exact ⟨j,hj,xj⟩
      · intro j hj x
        rw [first j (Finset.mem_insert_of_mem hj), Finset.forall_mem_insert]
        simp only [min j hj, true_implies, Set.mem_inter_iff, Set.mem_compl_iff]
        tauto
    · have : S i = T ∩ U i := by
        ext x
        rw [first i (Finset.mem_insert_self ..), Set.mem_inter_iff, and_iff_left_iff_imp]
        intro _ j hj l
        rcases Finset.mem_insert.mp hj with rfl|h
        · exact (lt_irrefl _ l).elim
        · exact (l.asymm (min j h)).elim
      rw [← this]
      exact @cells i

variable [ChowModelAPI k] [AffineHomotopyAPI k]
  (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  (k)

theorem mill : Mill p k where
  empty g := empty g
  invariant e := Flourishes.equiv (bequiv_of_model e)
  model X _ := by
    obtain ⟨Z,_,m,e⟩ := good_model p X
    exact ⟨_,m,e,inferInstance,inferInstance⟩
  bundle he h := by
    have htp := total_homotopy he
    have := htp.rep.source
    refine ⟨inferInstance,(Flourishes.equiv (bequiv_of_model (.proj p _))).mpr ?_⟩
    exact h.eval htp.degree htp.bijective.eval.2
  stratify U S op cov first cells := by
    apply (Flourishes.equiv (.iso (incl Set.univ))).mp
    exact peel U S op cells _ _ (by simpa) (by simpa)

end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
