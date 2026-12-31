module
public import OAI.NumberTheory.Langlands.AssemblyDefs
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# The diagram of stages

At a stage `p` (a partition of Ω), take the direct sum of V/K(a) for a
part. The map from V restricted to any p-decided mask is `Stage.send`.
It is locally a Contrib. Every genuine Contrib receives maps from the
stages.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Mask

variable {C : Ac} [Abel C] {M : Type*} [GeneralizedBooleanAlgebra M] {V X : C}
  {Ω : M} (K : M → Sb V) {p q r : Finpartition Ω} {a b : M}

public abbrev Stage (p : Finpartition Ω) := bipro fun i : p.parts => (K i).quot

namespace Stage

open Classical

public def send (p : Finpartition Ω) (a : M) : Mor V (Stage K p) :=
  bipro.lift fun i => if (i:M) ≤ a then (K i).proj else 0

public theorem send_proj (i : p.parts) (a : M) [Decidable ((i:M) ≤ a)] :
    send K p a ≫ₐ bipro.proj _ i = if (i:M) ≤ a then (K i).proj else 0 := by
  rw [send, bipro.lift_proj]
  split <;> simp_all

public theorem send_part (i : p.parts) :
    send K p i = (K i).proj ≫ₐ bipro.incl (fun i : p.parts => (K i).quot) i := by
  refine bipro.ext_in fun j => ?_
  rw [send_proj, Mor.seq_assoc]
  by_cases h : i = j
  · subst j; simp
  · rw [bipro.incl_proj_ne _ h, Mor.seq_zero, ite_eq_right]
    intro e
    exact h (Subtype.ext (p.disjoint.eq_of_le j.prop i.prop (p.ne_bot j.prop) e).symm)

public theorem send_bot (p : Finpartition Ω) : send K p ⊥ = 0 := by
  refine bipro.ext_in fun i => ?_
  simp [send_proj, p.ne_bot i.prop]

public theorem send_add (ha : Decides p a) (hab : Disjoint a b) :
    send K p (a ⊔ b) = send K p a + send K p b := by
  refine bipro.ext_in fun i => ?_
  rw [Mor.add_seq, send_proj, send_proj, send_proj]
  by_cases hi : (i:M) ≤ a
  · have hn : ¬ (i:M) ≤ b := fun h => p.ne_bot i.prop (le_bot_iff.mp (hab hi h))
    rw [ite_eq_left (hi.trans le_sup_left), ite_eq_left hi, ite_eq_right hn, add_zero]
  rw [ite_eq_right hi, zero_add]
  have h := (ha _ i.prop).resolve_left hi
  have he : (i:M) ≤ a ⊔ b ↔ (i:M) ≤ b :=
    ⟨fun h' => by
      rw [← inf_eq_left.mpr h', inf_sup_left, h.eq_bot, bot_sup_eq]; exact inf_le_right,
    fun e => e.trans le_sup_right⟩
  simp [he]

public theorem send_supp (p : Finpartition Ω) (a : M) :
    send K p (Ω ⊓ a) = send K p a :=
  bipro.ext_in fun i => by simp [send_proj, p.le i.prop]

variable {K}

public theorem kill (h : Antitone K) (p : Finpartition Ω) (a : M) :
    K a ≤ (send K p a).ker := by
  rw [← (K a).range_incl, Mor.range_le_ker_iff]
  refine bipro.ext_in fun i => ?_
  rw [Mor.seq_assoc, send_proj, Mor.zero_seq]
  split
  · simpa only [← Mor.range_le_ker_iff, Sb.range_incl, Sb.ker_proj] using h ‹_›
  · simp

public theorem ext {f g : Mor (Stage K p) X}
    (h : ∀ i ∈ p.parts, send K p i ≫ₐ f = send K p i ≫ₐ g) : f = g := by
  refine bipro.ext_out fun i => (K i).proj_epic.cancel.mp ?_
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, ← send_part, h _ i.prop]

public theorem range_le {f : Mor (Stage K p) X} {S : Sb X}
    (h : ∀ i ∈ p.parts, (send K p i ≫ₐ f).range ≤ S) : f.range ≤ S := by
  rw [← S.ker_proj, Mor.range_le_ker_iff]
  refine ext fun i hi => ?_
  rw [Mor.seq_zero, ← Mor.seq_assoc, ← Mor.range_le_ker_iff, S.ker_proj]
  exact h i hi

def parent (hqp : q ≤ p) (j : q.parts) : p.parts :=
  ⟨_, (hqp j.prop).choose_spec.1⟩
theorem le_parent (hqp : q ≤ p) (j : q.parts) : (j:M) ≤ parent hqp j :=
  (hqp j.prop).choose_spec.2

public def refineMap (h : Antitone K) (hqp : q ≤ p) : Mor (Stage K p) (Stage K q) :=
  bipro.lift fun j => bipro.proj _ (parent hqp j) ≫ₐ Sb.quotOfLE (h (le_parent hqp j))

public theorem send_refine (h : Antitone K) (hqp : q ≤ p) (ha : Decides p a) :
    send K p a ≫ₐ refineMap h hqp = send K q a := by
  refine bipro.ext_in fun j => ?_
  rw [Mor.seq_assoc, refineMap, bipro.lift_proj, ← Mor.seq_assoc, send_proj, send_proj]
  have hj := le_parent hqp j
  split
  · rw [ite_eq_left (hj.trans ‹_›), Sb.proj_quotOfLE]
  · have d := (ha _ (parent hqp j).prop).resolve_left ‹_›
    have : ¬ (j:M) ≤ a := fun e => q.ne_bot j.prop (le_bot_iff.mp (d hj e))
    rw [ite_eq_right this, Mor.zero_seq]

public theorem refine_id (h : Antitone K) (p : Finpartition Ω) :
    refineMap h (le_refl p) = aid _ :=
  ext fun _ hi => by rw [send_refine _ _ (decides_part hi), Mor.seq_aid]

public theorem refine_seq (h : Antitone K) (hqp : q ≤ p) (hrq : r ≤ q) :
    refineMap h hqp ≫ₐ refineMap h hrq = refineMap h (hrq.trans hqp) :=
  ext fun _ hi => by rw [← Mor.seq_assoc, send_refine _ _ (decides_part hi),
    send_refine _ _ ((decides_part hi).mono hqp), send_refine _ _ (decides_part hi)]

theorem send_sum (K : M → Sb V) (p : Finpartition Ω) (a : M) :
    ∑ i ∈ p.parts with i ≤ a, send K p i = send K p a := by
  refine bipro.ext_in fun j => ?_
  rw [Mor.sum_seq, Finset.sum_filter, Finset.sum_eq_single j.val]
  · simp [send_proj]
  · intro i hi hne
    have : ¬ (j:M) ≤ i := fun e =>
      hne (p.disjoint.eq_of_le j.prop hi (p.ne_bot j.prop) e).symm
    simp [send_proj, this]
  · simp

end Stage

variable {K} {b' : M → Mor V X}

namespace Contrib

public def leg (h : Contrib Ω K b') (p : Finpartition Ω) : Mor (Stage K p) X :=
  bipro.desc fun i => (K i).desc (b' i) (h.kill i)

variable (h : Contrib Ω K b')

public theorem send_leg_part (ha : a ∈ p.parts) :
    Stage.send K p a ≫ₐ h.leg p = b' a := by
  rw [Stage.send_part K ⟨a,ha⟩, Mor.seq_assoc, leg, bipro.incl_desc, Sb.proj_desc]

public theorem send_leg (ha : Decides p a) :
    Stage.send K p a ≫ₐ h.leg p = b' a := by
  classical
  rw [← Stage.send_sum, Mor.sum_seq]
  refine (Finset.sum_congr rfl (fun _ hi => h.send_leg_part (Finset.mem_filter.mp hi).1)).trans ?_
  rw [h.add.sum_filter ha, h.supp]

public theorem refine_leg (m : Antitone K) (hqp : q ≤ p) :
    Stage.refineMap m hqp ≫ₐ h.leg q = h.leg p :=
  Stage.ext fun _ hi => by rw [← Mor.seq_assoc, Stage.send_refine _ _ (decides_part hi),
    h.send_leg ((decides_part hi).mono hqp), h.send_leg_part hi]

public theorem leg_range_le {S : Sb X} (hp : ∀ i ∈ p.parts, (b' i).range ≤ S) :
    (h.leg p).range ≤ S :=
  Stage.range_le fun i hi => by rw [h.send_leg_part hi]; exact hp i hi

public theorem leg_anti (m : Antitone K) : Antitone (fun p => (h.leg p).range) := by
  intro q p hqp
  dsimp only
  rw [← h.refine_leg m hqp]
  exact Mor.range_seq_le ..

end Contrib
end OAI.NumberTheory.Langlands.LatticeModifications
