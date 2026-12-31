module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Offset

/-!
# Stitch cable and cuts

A prefix on a dial: sew auxiliary spectators on individual text
prefixes to get the full action on packets. Cut computation and mixer
seam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Supply

variable {I : Type} {M : Machine I} {i : I}
variable {l : Lamps M} (P : Plate l)

namespace Plate

variable {x y : Atom (M.N i) Grade}

theorem atom_bad (x : Atom (M.N i) Grade) (h : deg (word x) ≠ x.g) (r : Slip M i) :
    P.atom i x r = ⊥ := by
  classical
  rw [Plate.atom, Machine.orient, dite_eq_right h]
  simp

theorem atom_extend (s : (l i).Bright) {g : Grade} {X E : M.N i}
    (a : Posture x g X) (b : Posture y g (X ⊗ₒ E)) (r : Slip M i) :
    ((l i).eval.map (a.extend b (M.R i)).hom).push ((l i).wr (P.atom i x r) E)
      = P.atom i y r := by
  by_cases h : ∃ A, deg A = g
  · obtain ⟨A,rfl⟩ := h
    erw [P.atom_posture s a, P.atom_posture s b, s.wr_push,
      Active.wr_passive, Posture.extend_hom, ← Mor.seq_push, ← AF.map_seq,
      ← Mor.seq_assoc]
    have v : ∀ X Y : M.N i, ∀ e : IsoA X Y,
        e.hom ▷ₐ E ≫ₐ e.inv ▷ₐ E = aid _ :=
      fun _ _ e => ((e.tensor (.refl E)).hom_inv)
    rw [v,Mor.aid_seq,AF.map_seq,Mor.seq_push]
    exact congrArg (((l i).eval.map (b.iso (M.R i)).hom).push) (s.wr_assoc (P.signed i A r) X E)
  · rw [P.atom_bad x (fun e => h ⟨_,e.trans a.deg.symm⟩),
      P.atom_bad y (fun e => h ⟨_,e.trans b.deg.symm⟩), s.wr_bot]
    simp

theorem atom_sew (s : (l i).Bright) {g : Grade} {X}
    (a : Posture x g X) (y : Atom (M.N i) Grade) (r : Slip M i) :
    ((l i).eval.map (a.sew (M.R i) y).hom).push
        ((l i).wr (P.atom i ((Posture.stub _ g).mul y) r) X)
      = P.atom i (x.mul y) r :=
  P.atom_extend s _ _ r

end Plate

namespace Dial

variable {J : Type} [Fintype J] {A : J → Tokens} {E : J → M.N i}
variable {z : Pkt (M.N i) Grade} (c : Dial M i z A E) (p : Pkt (M.N i) Grade)

/-- Receipt row. -/
def rowSlip (r : (z.mul p).idx → Slip M i) (j) :
    ((M.perch i (A j)).mul p).idx → Slip M i :=
  fun k => r (c.idx j,k.2)

omit [Fintype J] in
theorem rowSlip_word (j k) :
    word (((M.perch i (A j)).mul p).term k) = word ((z.mul p).term (c.idx j,k.2)) := by
  unfold word
  exact congrArg undeg (congrArg (· + (p.term k.2).g) (c.pos j).deg)

private theorem stitch_push (j k) (r : Slip M i) (s : (l i).Bright) :
    ((l i).eval.map ((c.stitch p).incl j)).push
      ((l i).wr
        (((l i).eval.map (M.into i ((M.perch i (A j)).mul p) ((),k))).push
          (P.atom i _ r))
        (E j)) =
      ((l i).eval.map (M.into i (z.mul p) (c.idx j,k))).push (P.atom i _ r) := by
  rw [s.wr_push, Active.wr_passive]
  change ((l i).eval.map _).push
    (((l i).eval.map ((twig p (A j) (E j)).incl k)).push _) = _
  rw [← Mor.seq_push, ← AF.map_seq, incl_stitch]
  change ((l i).eval.map (((c.pos j).sew (M.R i) (p.term k)).hom ≫ₐ
    M.into i (z.mul p) (c.idx j,k))).push _ = _
  rw [AF.map_seq,Mor.seq_push]
  exact congrArg _ (P.atom_sew s (c.pos j) (p.term k) r)

theorem stitch_cut (r : (z.mul p).idx → Slip M i) (s : (l i).Bright) :
    ((c.stitch p).map (l i).eval).cut
      (fun j => (l i).wr (P.packet i _ (c.rowSlip p r j)) (E j)) =
      P.packet i (z.mul p) r := by
  apply eq_of_forall_ge_iff
  intro U
  rw [Cable.cut_le]
  simp only [Cable.map,Plate.packet,s.wr_finset]
  simp only [Mor.push_le_iff,Finset.sup_le_iff, Finset.mem_univ,forall_true_left]
  constructor
  · intro h ⟨j,k⟩
    obtain ⟨j,rfl⟩ := c.idx.surjective j
    rw [← Mor.push_le_iff, ← stitch_push P c p j k _ s, Mor.push_le_iff]
    exact h j ((),k)
  · rintro h j ⟨⟨⟩,k⟩
    rw [← Mor.push_le_iff, stitch_push P c p j k _ s, Mor.push_le_iff]
    exact h (c.idx j,k)

/-- Stitch seam, fusing wires with dial-prefix auxiliaries. -/
def seamStitch {o : Lamp (M.bench i)} (w : o.eye.Power) :
    (Lamp.mixer w E).fuse.Seam
      (fun j => o.eval (M.wire i ((M.perch i (A j)).mul p)))
      (o.eval (M.wire i (z.mul p))) :=
  Lamp.coil w E ((c.stitch p).map o.eval)

theorem seamStitch_arrow {p q} {o : Lamp (M.bench i)} (w : o.eye.Power)
    (f : Mat (M.R i) (M.bench i).A p q) :
    (c.seamStitch p w).Arrow (c.seamStitch q w)
      (fun j => o.eye.map (M.fire i (f.wl (M.perch i (A j)))))
      (o.eye.map (M.fire i (f.wl z))) := by
  rw [seamStitch,seamStitch,Lamp.coil_arrow]
  intro j
  have h := congrArg o.eye.map (c.stitch_natural f j)
  rw [Bench.Eye.map_seq,Bench.Eye.map_seq,Bench.Eye.map_wr] at h
  exact h

theorem seamStitch_cut (w : (l i).eye.Power) (s : (l i).Bright) (r) :
    (c.seamStitch p w).Cut
      (fun j => P.packet i _ (c.rowSlip p r j)) (P.packet i (z.mul p) r) := by
  rw [seamStitch,Fuse.Seam.Cut]
  refine (s.coil_cut _ _ _ _).trans ?_
  exact c.stitch_cut P p r s

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
