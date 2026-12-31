module

public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Strips

/-!
# Wages of flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG CategoryTheory GhostSystem.Lat
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X Y : Space k} {G : GD X} {H : GD Y} {s : GhostSystem p G n}
  [PerfectLocal p X] [PerfectLocal p G.arr]
  [PerfectLocal p Y] [PerfectLocal p H.arr]
  {L M N : s.Lat} {f : Y ⟶ X}

abbrev Coin (G : GD X) := ℚ ⊗[ℤ] EPic G

variable {r d : ℕ}

abbrev fee (h : L.Down r M) : EPic G := ((L.quot M h.le).det h.hasRank).cls

lemma fee_pull (h : L.Down r M) (u : H.Map G f) : EPic.pull u (fee h) = fee (h.pull u) :=
  (EQC.det_congr (asIso (L.toPull M h.le u)) _ (h.hasRank.pull f)).symm

def pay (w : Stave s d) : EPic G := ∑ i, fee (w.step i)

lemma pay_pull (w : Stave s d) (u : H.Map G f) : EPic.pull u (pay w) = pay (w.pull u) := by
  simp only [pay,map_sum,fee_pull]
  rfl

def Wage (L M : s.Lat) (a : EPic G) : Prop :=
  ∃ d, ∃ w : Stave s d, w.v 0 = L ∧ w.v (Fin.last d) = M ∧ pay w = a

lemma wage (w : Stave s d) : Wage (w.v 0) (w.v (Fin.last d)) (pay w) :=
  ⟨_,w,rfl,rfl,rfl⟩

lemma fee_same {L' M' : s.Lat} (h : L.Down r M) (h' : L'.Down r M')
    (l : L = L') (m : M = M') : fee h = fee h' := by
  subst L M; rfl

lemma pay_zero (w : Stave s 0) : pay w = 0 := by simp [pay]

lemma pay_succ (w : Stave s (d+1)) : pay w = fee (w.step 0) + pay w.tail := by
  rw [pay,Fin.sum_univ_succ]; rfl

namespace Wage

variable {a b : EPic G}

lemma pull (w : Wage L M a) (u : H.Map G f) :
    Wage (L.pull u) (M.pull u) (EPic.pull u a) := by
  obtain ⟨_,w,rfl,rfl,rfl⟩ := w
  rw [pay_pull]
  exact wage (w.pull u)

lemma empty (L : s.Lat) : Wage L L 0 := by
  simpa [pay_zero] using wage (Ribbon.refl (GhostSystem.Lat.Down 1) L)

lemma cons (w : Wage M N a) (h : L.Down 1 M) : Wage L N (fee h + a) := by
  obtain ⟨_,w,rfl,rfl,rfl⟩ := w
  refine ⟨_,w.cons L h,rfl,Ribbon.cons_last ..,?_⟩
  rw [pay_succ,Ribbon.tail_cons]
  rfl

lemma induction {P : s.Lat → s.Lat → EPic G → Prop}
    (zero : ∀ L, P L L 0)
    (step : ∀ {L M N a} (h : GhostSystem.Lat.Down 1 L M), Wage M N a → P M N a →
       P L N (fee h + a))
    (w : Wage L M a) : P L M a := by
  obtain ⟨d,w,rfl,rfl,rfl⟩ := w
  induction d with
  | zero =>
    rw [pay_zero]
    exact zero _
  | succ d ih =>
    rw [pay_succ]
    exact step (w.step 0) (wage w.tail) (ih w.tail)

lemma plus (u : Wage L M a) (v : Wage M N b) : Wage L N (a+b) := by
  revert v
  refine induction (P := fun L M a => Wage M N b → Wage L N (a+b)) ?_ ?_ u
  · intro L w
    rwa [zero_add]
  · intro L M P a h _ ih w
    rw [add_assoc]
    exact (ih w).cons h

lemma le (w : Wage L M a) : M ≤ L := by
  obtain ⟨_,w,rfl,rfl,_⟩ := w
  exact w.anti_stave (Fin.zero_le _)

lemma walk (w : Wage L M a) : UnitWalk L M :=
  induction (P := fun L M _ => UnitWalk L M) UnitWalk.refl
    (fun h _ ih => .trans (.down h) ih) w

end Wage

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
