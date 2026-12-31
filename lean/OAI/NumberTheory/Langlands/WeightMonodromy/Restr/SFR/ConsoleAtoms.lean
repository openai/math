module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pages
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Console
import OAI.NumberTheory.Langlands.SbFactor

/-!
Disjoint clopens as exact summands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

open TopologicalSpace

variable {C D : Ac.{0}} {J : AF C D}

section
variable [Abel C] [Abel D]

private theorem retract_exact (h : J.Exact) {K : AF C D}
    (p : AT J K) (i : AT K J) (e : i.seq p = .id _) : K.Exact := by
  have split X x : p.app X (i.app X x) = x := by
    simpa using congrArg (fun t : AT K K => t.app X x) e
  have mono X : (i.app X).Monic := fun x y h => by rw [← split X x, ← split X y, h]
  have nat {F G : AF C D} (t : AT F G) {X Y} (f : Mor X Y) x :
      t.app Y (F.map f x) = G.map f (t.app X x) := by
    rw [← Mor.seq_apply, t.natural, Mor.seq_apply]
  intro X Y Z f g hfg
  have a := h hfg
  refine ⟨fun x y h => mono X (a.monic ?_), ?_, ?_⟩
  · rw [← nat, ← nat, h]
  · intro y
    constructor
    · intro h
      obtain ⟨x,hx⟩ := (a.exact (i.app Y y)).mp (by rw [← nat, h, Mor.map_zero])
      exact ⟨_, (nat p f x).symm.trans (by rw [hx, split])⟩
    · rintro ⟨x,rfl⟩
      apply mono Z
      rw [nat, nat, Mor.map_zero]
      exact (a.exact _).mpr ⟨_,rfl⟩
  · intro z
    obtain ⟨y,hy⟩ := a.epic (i.app Z z)
    exact ⟨_, (nat p g y).symm.trans (by rw [hy, split])⟩

theorem Flags.summand (h : J.Exact) (e : AT J J) (he : e.seq e = e) : Flags.Summand e := by
  let i X := (e.app X).range.incl
  let p X := (e.app X).factor
  have m X : (i X).Monic := Sb.incl_monic _
  have pi X : p X ≫ₐ i X = e.app X := Mor.factor_incl _
  have ie X : i X ≫ₐ e.app X = i X := by
    have epi : (p X).Epic := Mor.factor_epic _
    apply epi.cancel.mp
    rw [← Mor.seq_assoc, pi]
    exact congrArg (fun t : AT J J => t.app X) he
  have ip X : i X ≫ₐ p X = aid _ := by
    apply (m X).cancel.mp
    rw [Mor.seq_assoc, pi, ie, Mor.aid_seq]
  let k {X Y} (f : Mor X Y) := i X ≫ₐ J.map f ≫ₐ p Y
  have ki {X Y} (f : Mor X Y) : k f ≫ₐ i Y = i X ≫ₐ J.map f := by
    unfold k
    rw [Mor.seq_assoc, Mor.seq_assoc, pi, e.natural, ← Mor.seq_assoc, ie]
  let K : AF C D := {
    obj X := (e.app X).range.obj
    map := k
    map_aid X := by simp [k, ip]
    map_seq {X Y Z} f g := by
      apply (m Z).cancel.mp
      rw [ki, J.map_seq, Mor.seq_assoc (k f), ki, ← Mor.seq_assoc (k f), ki, Mor.seq_assoc]
    map_add f g := by simp [k, Mor.add_seq, Mor.seq_add]
  }
  let incl : AT K J := ⟨i, fun f => ki f⟩
  have pk {X Y} (f : Mor X Y) : J.map f ≫ₐ p Y = p X ≫ₐ k f := by
    apply (m Y).cancel.mp
    rw [Mor.seq_assoc, pi, e.natural, Mor.seq_assoc, ki, ← Mor.seq_assoc, pi]
  let pr : AT J K := ⟨p, fun f => pk f⟩
  have eq : incl.seq pr = .id _ := AT.ext ip
  exact ⟨K,pr,incl,retract_exact h pr incl eq, AT.ext pi, eq⟩

end

namespace Console

variable (W : Console J)

/-- Projectors sum for a clopen partition. -/
theorem op_sum {ι : Type} (U : ι → Clopens W.S)
    (disj : Pairwise fun i j => Disjoint (U i) (U j))
    (t : Finset ι) (V : Clopens W.S)
    (cover : ∀ s, s ∈ V ↔ ∃ i ∈ t, s ∈ U i) :
    W.op V = ∑ i ∈ t, W.op (U i) := by
  classical
  have hv : V = t.sup U := by
    ext s
    simpa using cover s
  rw [hv]
  clear cover hv
  induction t using Finset.induction_on with
  | empty => simp [W.op_bot]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, W.op_sup, ih]
    exact Finset.disjoint_sup_right.mpr fun j hj => disj (ne_of_mem_of_not_mem hj hi).symm

variable {k l : ℕ}

/-- Partition of console by clopen events. -/
def cell (U : Fin k → Clopens W.S) (e : Fin k → Bool) : Clopens W.S :=
  ⟨{s | ∀ i, s ∈ U i ↔ e i = true}, by
    rw [Set.ofPred_forall]
    refine isClopen_iInter_of_finite fun i => ?_
    cases e i
    · simp; exact (U i).isClopen.compl
    · simpa using (U i).isClopen⟩

variable (U : Fin k → Clopens W.S)

theorem mem_cell (e) (s) : s ∈ W.cell U e ↔ ∀ i, s ∈ U i ↔ e i = true := Iff.rfl

theorem covers (s : W.S) : ∃ e, s ∈ W.cell U e := by
  classical
  exact ⟨fun i => decide (s ∈ U i), fun i => decide_eq_true_iff.symm⟩

theorem cell_disjoint : Pairwise fun e d => Disjoint (W.cell U e) (W.cell U d) := by
  intro e d h
  rw [disjoint_iff]
  ext s
  refine ⟨fun hc => (h ?_).elim, False.elim⟩
  obtain ⟨he, hd⟩ : s ∈ W.cell U e ∧ s ∈ W.cell U d := hc
  funext i
  exact Bool.eq_iff_iff.mpr ((he i).symm.trans (hd i))

theorem full : (∑ e, W.op (W.cell U e)) = AT.id _ := by
  rw [← W.op_top]
  refine (W.op_sum _ (W.cell_disjoint U) _ ⊤ (fun s => ⟨fun _ => ?_, fun _ => trivial⟩)).symm
  simpa using W.covers U s

theorem sum_event (i : Fin k) :
    ∑ e ∈ Finset.univ.filter (fun e => e i = true), W.op (W.cell U e) = W.op (U i) := by
  refine (W.op_sum _ (W.cell_disjoint U) _ _ (fun s => ?_)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨e,he⟩ := W.covers U s
    exact ⟨e, (he i).mp hs, he⟩
  · rintro ⟨e,h,he⟩
    exact (he i).mpr h

theorem refine_cell (i : Fin l → Fin k) (e : Fin l → Bool) :
    W.op (W.cell (U ∘ i) e) =
      ∑ d ∈ Finset.univ.filter (fun d => d ∘ i = e), W.op (W.cell U d) := by
  refine W.op_sum _ (W.cell_disjoint U) _ _ (fun s => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨d,hd⟩ := W.covers U s
    exact ⟨d, funext (fun j => Bool.eq_iff_iff.mpr ((hd _).symm.trans (hs j))), hd⟩
  · rintro ⟨d,rfl,hd⟩ j
    exact hd _

end Console
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
