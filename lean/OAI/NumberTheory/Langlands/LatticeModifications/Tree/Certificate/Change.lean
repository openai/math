module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Approx

/-!
# Changing source by an isomorphism
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V W : Ac.{0}} {A A' B Y : V} {M N : Type} {s : Stencil A M}

lemma map_pre (L : AF V W) (f : Mor A' A) :
    (s.pre f).map L = (s.map L).pre (L.map f) := by
  simp only [Stencil.map, Stencil.pre, L.map_seq]

lemma map_attach (L : AF V W) (g : N → Mor A B) :
    (s.attach g).map L = (s.map L).attach (fun n => L.map (g n)) := by
  have h : ((s.attach g).map L).line =
      ((s.map L).attach (fun n => L.map (g n))).line := by
    funext l
    rcases l with (⟨l,n⟩|m) <;> rfl
  exact congrArg (Stencil.mk _) h

lemma Basic.pre {v : Vec M Y A} (h : Basic s v) (i : IsoA A' A) :
    Basic (s.pre i.hom) (send i.inv v) := by
  obtain ⟨l,w,a,rfl⟩ := h
  refine ⟨l,send i.inv w, ?_, send_fold ..⟩
  change dot (fun m => i.hom ≫ₐ (s.line l).row m) (send i.inv w) = 0
  simpa only [dot_send, i.inv_hom_seq]

variable [Abel V] [Measured V] {r : M → Mor A B}

lemma Solved.pre (h : Solved s r) (i : IsoA A' A) :
    Solved (s.pre i.hom) (fun m => i.hom ≫ₐ r m) := by
  intro Y v hv ε hp
  obtain ⟨Z,p,b,ι,_,w,c,e⟩ := h (send i.hom v) (by rwa [dot_send]) ε hp
  refine ⟨Z,p,b,ι,inferInstance,_,fun j => (c j).pre i,?_⟩
  rw [← map_sum, ← e, send_restrict, send_send, i.hom_inv, send_aid]

lemma solved_aid (s' : Stencil A Unit) : Solved s' (fun _ => aid A) := by
  intro Y v hv
  have eq : Finsupp.single () (v ()) = v :=
    Finsupp.ext fun | () => Finsupp.single_eq_same
  rw [← eq, dot_single, Mor.seq_aid] at hv
  rw [← eq, hv, Finsupp.single_zero]
  exact Almost.zero.approx

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
