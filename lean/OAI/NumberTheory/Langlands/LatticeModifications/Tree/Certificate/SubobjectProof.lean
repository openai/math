module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.RelationCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Subobjects
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Profiles
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Approx
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Choose

/-!
# Reading finite relations as subobject closure
-/

section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} [Abel V] {I M : Type} [Finite I]
  {A B Y : V} {s : Stencil A M} {v : Vec M Y A}

open Filter

private lemma basic_range (h : Basic s v) :
    ∀ᶠ d : Finset M in atTop,
      ∃ T, Elementary s d T ∧ (dot (multiples A d) v).range ≤ T := by
  obtain ⟨l,w,e,rfl⟩ := h
  obtain ⟨J,_,k,p,hp⟩ := represents_some w
  rw [hp] at e
  filter_upwards [eventually_folds (fun j => (s.line l).index (k j))] with d ⟨f,hf⟩
  refine ⟨_,⟨l,J,inferInstance,k,f,hf,rfl⟩,?_⟩
  rw [dot_fold, hp, multiples_matrix hf, Mor.range_seq]
  exact (gather A f).push_mono (Mor.range_le_ker_iff.mpr e)

private lemma cert_range (h : Certified s v) :
    ∀ᶠ d : Finset M in atTop,
      ∃ ts : Finset (Sb (Wires d A)), (∀ T ∈ ts, Elementary s d T) ∧
        (dot (multiples A d) v).range ≤ ts.sup id := by
  classical
  obtain ⟨ι,_,w,g,rfl⟩ := h
  filter_upwards [eventually_all.mpr (fun i => basic_range (g i))] with d hd
  choose T ht he using hd
  let ts := Finset.univ.image T
  let S := ts.sup id
  refine ⟨ts,?_,?_⟩
  · intro t h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ht i
  · change _ ≤ S
    rw [← S.ker_proj, Mor.range_le_ker_iff, map_sum, Mor.sum_seq]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Mor.range_le_ker_iff, S.ker_proj]
    exact (he i).trans (Finset.le_sup (f := id) (show T i ∈ ts by simp [ts]))

private lemma cert_contains (h : Certified s v)
    {m : I → M} {p : Mor Y (Wires I A)} (hv : Represents v m p) :
    ∃ U, Generated s m U ∧ p.range ≤ U := by
  obtain ⟨d,⟨f,hf⟩,ts,a,b⟩ := ((eventually_folds m).and (cert_range h)).exists
  refine ⟨_,⟨d,f,hf,ts,a,rfl⟩,?_⟩
  have e : matrix (multiples A d) m = gather A f :=
    multiples_matrix (j := fun i => i) hf
  rw [hv, e, Mor.range_seq] at b
  exact Mor.push_le_iff.mp b

variable [Measured V] {r : M → Mor A B}

private lemma elem_le_kernel (t : Exact s r)
    {d : Finset M} {T} (h : Elementary s d T) :
    T ≤ (matrix r ((↑) : d → M)).ker := by
  obtain ⟨l,J,_,k,f,hf,rfl⟩ := h
  let K := (matrix (s.line l).row k).ker
  obtain ⟨w,g⟩ := profile_of k K.incl
  have b : Basic s (fold (s.line l).index w) :=
    ⟨l,w, by rw [g]; exact Mor.le_ker_iff.mp le_rfl, rfl⟩
  rw [Mor.push_le_iff, ← Mor.ker_seq, gather_matrix r hf, Mor.le_ker_iff]
  have e := (t.kernel_iff _).mpr b.almost.approx
  rw [dot_fold, g] at e
  exact e

/-- The finite-row kernel is the length closure of generated
relations. More explicitly: every generated subobject lies in the
kernel; there are such subobjects within any prescribed positive
error in length. -/
public theorem finite_kernel (t : Exact s r) (m : I → M) :
    (∀ U, Generated s m U → U ≤ (matrix r m).ker) ∧
    ∀ ε : ℝ, 0 < ε → ∃ U, Generated s m U ∧
      (len V).sb (matrix r m).ker - (len V).sb U < ε := by
  constructor
  · rintro U ⟨d,f,hf,ts,a,rfl⟩
    rw [← gather_matrix r hf, Mor.ker_seq]
    exact (gather A f).pull_mono (Finset.sup_le fun T h => elem_le_kernel t (a T h))
  · intro ε hp
    let K := (matrix r m).ker
    obtain ⟨v,h⟩ := profile_of m K.incl
    have a : Approx s v :=
      (t.kernel_iff _).mp (by rw [h]; exact Mor.le_ker_iff.mp le_rfl)
    obtain ⟨Z,p,e,c⟩ := a ε hp
    have hv : Represents (restrict p v) m (p ≫ₐ K.incl) := by
      intro B r
      rw [← seq_dot, h, Mor.seq_assoc]
    obtain ⟨U,u,b⟩ := cert_contains c hv
    refine ⟨U,u,lt_of_le_of_lt (sub_le_sub_left ((len V).sb_mono b) _) ?_⟩
    change len V K.obj - (len V).rk (p ≫ₐ K.incl) < ε
    rw [(len V).rk_seq_monic p K.incl_monic, ← shortfall_eq]
    exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
