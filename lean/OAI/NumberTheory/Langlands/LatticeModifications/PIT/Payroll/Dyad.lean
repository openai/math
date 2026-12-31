module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.BaseJump

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {n : ℕ} {i : I}
variable {Y : Fin n → I → Tokens}


lemma split_edge {u v : Vtx (n+1)} (e : Edge u v) :
    (e.step.choose = 0 ∧ u 0 = false ∧ v 0 = true ∧ Fin.tail u = Fin.tail v) ∨
    ∃ a : Edge (Fin.tail u) (Fin.tail v), e.step.choose = a.step.choose.succ ∧ u 0 = v 0 := by
  have h := e.step.choose_spec
  revert h
  generalize e.step.choose = j
  induction j using Fin.cases with
  | zero =>
    intro h
    left
    exact ⟨rfl,h.src,h.tgt,funext fun i => h.same _ (Fin.succ_ne_zero i)⟩
  | succ j =>
    intro h
    have t : Step (Fin.tail u) (Fin.tail v) j :=
      ⟨h.src,h.tgt,fun k ne => h.same _ (by simpa)⟩
    right
    refine ⟨t.edge,congrArg Fin.succ ?_,h.same _ (Fin.succ_ne_zero j).symm⟩
    by_contra ne
    exact t.ne (t.edge.step.choose_spec.same _ ne)

abbrev round (q : Hop M i n) (j : M.Mask i) :
    Entries (fun v : Vtx (n+1) => q.atV (Fin.tail v)) :=
  fun _ _ e => q.walk j (fun _ => e.le _)

variable {q : Motion M n} {f : ∀ k, Op (Y k) (ped q)} (v : Viewer M)

private lemma relief (s : (q i).Sound) {u z} (d : u ≤ z) (k : u = z) :
    (Posture.refl ((q i).atV u)).Writes (.refl _)
      (h := deg (Band.gains Y 0 i)) ((Band.ops f 0).val i) ((q i).walk (v.mask i) d) := by
  subst z
  rw [s.id]
  exact writes_zero _ _


lemma dyad (a : ∀ᶠ i in s.U.f, (q i).Sound) (w : Executes s q v f) :
    ∀ᶠ i in s.U.f, Spark (Band.ops f) i (round (q i) (v.mask i)) := by
  filter_upwards [a,w] with i s b
  refine ⟨s.rank,fun _ => .refl _,?_⟩
  intro u z e
  obtain ⟨p,_,_,k⟩|⟨d,p,_⟩ := split_edge e
  · rw [p]
    exact relief v s _ k
  · rw [p]
    obtain ⟨h,t⟩ := b _ _ d
    exact Posture.writes_refl (x := (q i).atV (Fin.tail u)) (y := (q i).atV (Fin.tail z))
      (f := (f d.step.choose).val i) h t

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
