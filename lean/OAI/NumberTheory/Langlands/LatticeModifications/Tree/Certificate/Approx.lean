module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Vectors
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

/-!
# Composing approximate certificates via successive covers

In the proof we use the strengthened form Almost, which allows
producing a certificate after every base change. This avoids
pullbacks in composing certificates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} {A B X Y Z : V} {M N : Type} {s : Stencil A M} {v w : Vec M Y A}

lemma Basic.restr (h : Basic s v) (p : Mor Z Y) : Basic s (restrict p v) := by
  obtain ⟨l,u,e,rfl⟩ := h
  exact ⟨l, restrict p u, by rw [← seq_dot,e,Mor.seq_zero], restrict_fold ..⟩

lemma Certified.restr (h : Certified s v) (p : Mor Z Y) : Certified s (restrict p v) := by
  obtain ⟨ι,_,u,g,rfl⟩ := h
  exact ⟨ι, inferInstance, fun i => restrict p (u i), fun i => (g i).restr p, map_sum ..⟩

lemma Certified.add (hv : Certified s v) (hw : Certified s w) : Certified s (v + w) := by
  obtain ⟨ι,_,u,g,rfl⟩ := hv
  obtain ⟨κ,_,u',g',rfl⟩ := hw
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim u u', ?_, ?_⟩
  · rintro (i|j)
    · exact g i
    · exact g' j
  · rw [Fintype.sum_sum_type]; rfl

variable [Abel V] [Measured V]

def shortfall (p : Mor Z Y) : ℝ := len V p.range.quot

lemma shortfall_eq (p : Mor Z Y) : shortfall p = len V Y - (len V).rk p :=
  eq_sub_of_add_eq' ((len V).sb_add_quot p.range)

lemma shortfall_half {p : Mor Z Y} {q : Mor X Z} {ε : ℝ}
    (a : shortfall p < ε / 2) (b : shortfall q < ε / 2) : shortfall (q ≫ₐ p) < ε := by
  rw [shortfall_eq] at a b ⊢
  linarith [(len V).le_rk_seq_add q p]

def Almost (s : Stencil A M) (v : Vec M Y A) : Prop :=
  ∀ ⦃Z⦄ (p : Mor Z Y), Approx s (restrict p v)

lemma Almost.approx (h : Almost s v) : Approx s v :=
  restrict_aid v ▸ h (aid Y)

lemma Certified.almost (h : Certified s v) : Almost s v := by
  intro Z p ε hp
  refine ⟨Z, aid Z, ?_, (h.restr p).restr _⟩
  change shortfall (aid Z) < ε
  simpa only [shortfall_eq, Length.rk_aid, sub_self]

lemma Almost.zero : Almost s (0 : Vec M Y A) :=
  Certified.almost ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, by simp⟩

lemma Basic.almost (h : Basic s v) : Almost s v :=
  Certified.almost ⟨Unit, inferInstance, fun _ => v, fun _ => h, by rw [Fintype.sum_unique]⟩

lemma Almost.add (hv : Almost s v) (hw : Almost s w) : Almost s (v+w) := by
  intro Z p ε hp
  obtain ⟨_,a,ha,ca⟩ := hv p _ (half_pos hp)
  obtain ⟨_,b,hb,cb⟩ := hw (a ≫ₐ p) _ (half_pos hp)
  refine ⟨_, b ≫ₐ a, shortfall_half ha hb, ?_⟩
  rw [map_add, map_add, ← restrict_restrict, ← restrict_restrict b a, restrict_restrict a p w]
  exact (ca.restr b).add cb

lemma Almost.sum {ι} (d : Finset ι) (f : ι → Vec M Y A)
    (h : ∀ i ∈ d, Almost s (f i)) : Almost s (∑ i ∈ d, f i) := by
  classical
  induction d using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i d hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma approx_step (h : ∀ ε : ℝ, 0 < ε →
    ∃ (Z : V) (p : Mor Z Y), shortfall p < ε ∧ Almost s (restrict p v)) :
    Approx s v := by
  intro ε hp
  obtain ⟨_,p,a,g⟩ := h _ (half_pos hp)
  obtain ⟨_,q,b,c⟩ := g.approx _ (half_pos hp)
  exact ⟨_, q ≫ₐ p, shortfall_half a b, (restrict_restrict q p v) ▸ c⟩

variable (g : N → Mor A B) (n : N)

omit [Abel V] [Measured V] in
lemma Basic.attach (h : Basic s v) :
    Basic (s.attach g) (fold (fun m => (m,n)) v) := by
  obtain ⟨l,w,a,rfl⟩ := h
  exact ⟨.inl (l,n), w, a, fold_fold ..⟩

lemma Approx.attach (h : Approx s v) :
    Approx (s.attach g) (fold (fun m => (m,n)) v) := by
  intro ε hp
  obtain ⟨_,p,a,ι,_,u,b,e⟩ := h ε hp
  refine ⟨_,p,a,ι,inferInstance,_,fun i => (b i).attach g n,?_⟩
  rw [restrict_fold, e, map_sum]

/-- Induction invariant. -/
def Solved (s : Stencil A M) (r : M → Mor A B) :=
  ∀ ⦃Y⦄ (v : Vec M Y A), dot r v = 0 → Approx s v

lemma Solved.column {B' : V} {r : M → Mor A B'}
    (h : Solved s r) (hv : dot r v = 0) :
    Almost (s.attach g) (fold (fun m => (m,n)) v) := by
  intro Z p
  rw [restrict_fold]
  apply Approx.attach
  exact h _ (by rw [← seq_dot, hv, Mor.seq_zero])

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
