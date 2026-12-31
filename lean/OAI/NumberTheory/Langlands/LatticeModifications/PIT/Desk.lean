module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Drawer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cablecut

/-!
# Drawing up solution cuts

Aggregating finite tables before looking through the lamp.
If a column is captured by the solution cut, produce
lift columns modulo target-predecessor cuts. Entries and
lifts remain on the bank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {B : Bench} {p : Lamp B} {D T : B.N} {r : B.S.Region}
    {I J : Type} [Fintype I] [Fintype J] {X : I → B.N} {Y : J → B.N}

theorem Drawer.cable {U : ∀ i, p.Cut (X i)} (h : ∀ i, Drawer r (U i))
    (b : Cable X D) :
    Drawer r ((b.map p.eval).cut U) := by
  let w := b.map p.eval
  let Q i := (w.incl i).push (U i)
  have e : w.cut U = Finset.univ.sup Q :=
    le_antisymm (w.cut_le.mpr fun i => Finset.le_sup (f := Q) (Finset.mem_univ i))
      (Finset.sup_le fun i _ => w.incl_push _ _)
  rw [e]
  refine Finset.sup_induction bot (fun _ x _ y => sup x y) ?_
  intro i _
  change Drawer r ((p.eval.map _).push _)
  rw [← p.eye.map_passive]
  exact (h i).push (B.s.supports_passive ..)

namespace Desk

/-- Active column to a passive BP. -/
def lift (a : ∀ j, B.Arr D (Y j)) : B.Arr D (bipro Y) :=
  ∑ j, a j ≫ₐ B.F.map (bipro.incl Y j)

def mat (a : ∀ j i, B.Arr (X i) (Y j)) : B.Arr (bipro X) (bipro Y) :=
  lift fun j => ∑ i, B.F.map (bipro.proj X i) ≫ₐ a j i

theorem lift_proj (a : ∀ j, B.Arr D (Y j)) (j) :
    lift a ≫ₐ B.F.map (bipro.proj Y j) = a j := by
  simp only [lift,Mor.sum_seq,Mor.seq_assoc,← B.F.map_seq]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k h; simp [bipro.incl_proj_ne _ h]

theorem support_sum {f : J → B.Arr D T} (h : ∀ j, B.s.Supports r (f j)) :
    B.s.Supports r (∑ j, f j) :=
  Finset.sum_induction f (B.s.Supports r) (fun _ _ x y => x.add y) (B.s.supports_zero ..)
    (fun i _ => h i)

private theorem support_lift {a : ∀ j, B.Arr D (Y j)} (h : ∀ j, B.s.Supports r (a j)) :
    B.s.Supports r (lift a) :=
  support_sum fun j => (h j).seq (B.s.supports_passive ..)

private theorem support_mat {a : ∀ j i, B.Arr (X i) (Y j)}
    (h : ∀ j i, B.s.Supports r (a j i)) : B.s.Supports r (mat a) :=
  support_lift fun j => support_sum fun i => (B.s.supports_passive ..).seq (h j i)

variable (p)

abbrev wire (Y : J → B.N) := (Cable.bp Y).map p.eval

theorem eye_lift (a : ∀ j, B.Arr D (Y j)) :
    p.eye.map (lift a) = bipro.lift (fun j => p.eye.map (a j)) ≫ₐ (wire p Y).frame.hom := by
  refine (wire p Y).ext_in fun j => ?_
  rw [Mor.seq_assoc,Cable.frame_proj,bipro.lift_proj]
  change _ ≫ₐ p.eval.map (bipro.proj Y j) = _
  rw [← p.eye.map_passive,← p.eye.map_seq,lift_proj]

private theorem eye_sum (f : I → B.Arr D T) :
    p.eye.map (∑ i, f i) = ∑ i, p.eye.map (f i) :=
  p.eye.view.map_sum ..

theorem eye_mat (a : ∀ j i, B.Arr (X i) (Y j)) :
    (wire p X).frame.hom ≫ₐ p.eye.map (mat a) =
      bipro.matrix (fun j i => p.eye.map (a j i)) ≫ₐ (wire p Y).frame.hom := by
  refine (wire p Y).ext_in fun j => ?_
  rw [mat,eye_lift]
  simp only [Mor.seq_assoc,Cable.frame_proj,bipro.matrix_proj,bipro.lift_proj]
  simp only [eye_sum,p.eye.map_seq,p.eye.map_passive,Mor.seq_sum]
  change ∑ i, (wire p X).frame.hom ≫ₐ (wire p X).proj i ≫ₐ _ = _
  simp only [← Mor.seq_assoc,Cable.frame_proj]
  refine bipro.ext_out fun i => ?_
  simp only [Mor.seq_sum,← Mor.seq_assoc]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k h
    rw [bipro.incl_proj_ne _ (Ne.symm h), Mor.zero_seq]

variable (a : ∀ j, B.Arr D (Y j)) (b : ∀ j i, B.Arr (X i) (Y j))
    (U : ∀ i, p.Cut (X i)) (V : ∀ j, p.Cut (Y j))

def cut :=
  (bipro.lift fun j => p.eye.map (a j)).pull
    ((bipro.matrix fun j i => p.eye.map (b j i)).push (Sb.prodPi U) ⊔ Sb.prodPi V)

theorem aggregate : cut p a b U V =
    (p.eye.map (lift a)).pull
      ((p.eye.map (mat b)).push ((wire p X).cut U) ⊔ (wire p Y).cut V) := by
  rw [Cable.cut,Cable.cut,eye_lift,Mor.seq_pull,← Mor.seq_push,eye_mat,Mor.seq_push,
    ← Mor.push_sup,(wire p Y).frame.hom_monic.pull_push]
  rfl

variable {p a b U V}

/-- Drawables for the entries of the solution cut. -/
structure Ready (r : B.S.Region) (p : Lamp B)
    (a : ∀ j, B.Arr D (Y j)) (b : ∀ j i, B.Arr (X i) (Y j))
    (U : ∀ i, p.Cut (X i)) (V : ∀ j, p.Cut (Y j)) : Prop where
  u (i) : Drawer r (U i)
  v (j) : Drawer r (V j)
  lhs (j) : B.s.Supports r (a j)
  rhs (j i) : B.s.Supports r (b j i)

theorem Ready.drawer (hr : B.S.Bank r) (rich : p.eye.Rich)
    (h : Ready r p a b U V) :
    Drawer r (cut p a b U V) := by
  rw [aggregate]
  exact (((Drawer.cable h.u _).push (support_mat h.rhs)).sup
    (Drawer.cable h.v _)).pull hr rich (support_lift h.lhs)

theorem Ready.solve (hr : B.S.Bank r) (rich : p.eye.Rich)
    (h : Ready r p a b U V) {g : B.Arr T D}
    (hg : B.s.Supports r g) (w : (p.eye.map g).range ≤ cut p a b U V) :
    ∃ q : ∀ i, B.Arr T (X i),
      (∀ i, B.s.Supports r (q i)) ∧ (∀ i, (p.eye.map (q i)).range ≤ U i) ∧
      ∀ j, (p.eye.map (g ≫ₐ a j - ∑ i, q i ≫ₐ b j i)).range ≤ V j := by
  rw [aggregate, ← Mor.push_le_iff, ← Mor.range_seq, ← p.eye.map_seq] at w
  obtain ⟨q,k,l,z⟩ := (Drawer.cable h.u _).lift_mod hr rich (Drawer.cable h.v _)
    (hg.seq (support_lift h.lhs)) (support_mat h.rhs) w
  refine ⟨fun i => q ≫ₐ B.F.map (bipro.proj X i),
    fun i => k.seq (B.s.supports_passive ..), fun i => ?_, fun j => ?_⟩
  · rw [p.eye.map_seq, p.eye.map_passive, Mor.range_seq]
    exact (wire p X).le_cut.mp l i
  · have d := (wire p Y).le_cut.mp z j
    change (p.eval.map (bipro.proj Y j)).push _ ≤ _ at d
    rw [← p.eye.map_passive, ← Mor.range_seq, ← p.eye.map_seq] at d
    simp only [Mor.sub_seq, Mor.seq_assoc, lift_proj, mat, Mor.seq_sum] at d
    simpa only [Mor.seq_assoc] using d

end Desk

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
