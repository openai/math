module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Heat
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Peak Axis: forming the team in fixed-refinement payment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter PIT.Forge


lemma eventually_choose {I : Type} {f : Filter I} {X : I → Type}
    (inh : ∀ i, Nonempty (X i)) {P : ∀ i, X i → Prop} (h : ∀ᶠ i in f, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in f, P i (x i) := by
  classical
  exact ⟨fun i => if a : ∃ x, P i x then a.choose else (inh i).some,
    h.mono fun i hi => by beta_reduce; rw [dite_eq_left hi]; exact hi.choose_spec⟩

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}


namespace Dawn
variable (d : Dawn v)

def permit (s : Stock v) (W : v.Years → Tokens) (k : ℕ) (u : v.Pick) :
    Annual.Permit v.machine :=
  fun y => (d.forge s 0).Atom v.st W (fun _ => k) y (u y.1)

variable {s : Stock v} {W : v.Years → Tokens} {u : v.Pick}

private theorem wreath {y : v.Years} {k : ℕ} {A x} {l : ℕ}
    (h : (v.machine.book y).Twisted (d.permit s W k u y) l A x) :
    Tokens.Plain A ∧ A ⊆ W y ∧ Tokens.width A = l • (d.unit k).w := by
  induction h with
  | atom w => exact ⟨w.1.plain,w.1.inside,by rw [one_smul]; exact w.1.width⟩
  | pair cat _ _ i j =>
    obtain ⟨g,rfl⟩ := cat
    exact ⟨i.1.union j.1,Finset.union_subset i.2.1 j.2.1,
      by rw [Tokens.width_union g,i.2.2,j.2.2,add_smul]⟩

-- plain works also at variable refinement
theorem plain {t : ℚ} {k : v.Years → ℕ}
    {Y : Fin (n+1) → v.Years → Tokens} {E : Battery v.machine}
    {f : ∀ j, StepOp (Y j) E}
    (h : (d.forge s n).Runs v.st W k (Envelope.selection u) t f) (j) :
    ∀ᶠ y in v.st.U.f, (Y j y).Plain := by
  filter_upwards [h] with y h
  obtain ⟨x,-,w⟩ := h
  exact (d.wreath (u:=u) (s:=s) (k:=k y) (W:=W) (w j)).1

lemma scale_coords (k : ℕ) {t : ℚ} (tp : 0 < t)
    (align : (count k t : ℚ) * mesh k = t) :
    (d.scale t tp).w = count k t • (d.unit k).w ∧
    (d.scale t tp).j = count k t • (d.unit k).j ∧
    (d.scale t tp).f = count k t • (d.unit k).f := by
  simp only [unit, scale, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, align]
  simp

variable {k : ℕ} {t : ℚ}
variable {Y : Fin (n+1) → v.Years → Tokens} {E : Battery v.machine}
variable {f : ∀ j, StepOp (Y j) E}

theorem team (w : Reserve v.st W)
    (h : (d.forge s n).Runs v.st W (fun _ => k) (Envelope.selection u) t f)
    (disj : ∀ᶠ y in v.st.U.f, Pairwise (fun j l => Disjoint (Y j y) (Y l y)))
    (tp : 0 < t) (align : (count k t : ℚ) * mesh k = t) :
    Bakery.Team v.wide (d.scale t tp).w Y := by
  have c := d.scale_coords k tp align
  have pieces : ∀ᶠ y in v.st.U.f, ∀ j,
      Y j y ⊆ W y ∧ (Y j y).width = (d.scale t tp).w := by
    filter_upwards [h] with y h j
    obtain ⟨x,-,wx⟩ := h
    rw [c.1]
    exact (d.wreath (u:=u) (s:=s) (wx j)).2
  have sub : ∀ᶠ y in v.st.U.f, full Y y ⊆ W y :=
    pieces.mono fun _ hy => Finset.biUnion_subset.mpr fun j _ => (hy j).1
  have v' := w.mono sub
  refine ⟨v'.toAllowed, Turret.buffered_out v'.spare.roleSpare, disj, d.plain h, fun j => ?_⟩
  exact (Approaches.const (d.scale t tp).support).congr
    (pieces.mono fun _ hy => (hy j).2.symm)

theorem buttons
    (h : (d.forge s n).Runs v.st W (fun _ => k) (Envelope.selection u) t f) :
    ∃ x : ∀ j, Button v.machine (Y j), Plays v.wide f x ∧
      ∀ j, Annual.Twist v.wide (d.permit s W k u) (count k t) (x j) := by
  have inh : ∀ y : v.Years,
      Nonempty (∀ j, Spigot (v.machine.V y (Y j y))) :=
    fun _ => ⟨fun _ => s.spark d _ (u _) _⟩
  obtain ⟨x,xx⟩ := eventually_choose inh h
  exact ⟨fun j y => x y j, xx.mono fun _ g => g.1, fun j => xx.mono fun _ g => g.2 j⟩

end Dawn
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
