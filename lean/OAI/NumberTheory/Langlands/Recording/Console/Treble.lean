module

public import OAI.NumberTheory.Langlands.Recording.Console.Strip

/-! Triangular contraction of shear. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

private def twin {J : Type} {C : Ac.{0}} {X : C}
    (p : BiproData (fun _ : J => X)) : BiproData (fun _ : J => bip X X) where
  obj := bip p.obj p.obj
  incl i := bip.map (p.incl i) (p.incl i)
  proj i := bip.map (p.proj i) (p.proj i)
  diag i := by simp [bip.map_seq_map,p.diag]
  off h := by
    simp [bip.map_seq_map,p.off h]
    apply bip.ext_out <;> simp
  ext_out h := by
    apply bip.ext_out
    · exact p.ext_out fun i => by simpa using congrArg (bip.inl ≫ₐ ·) (h i)
    · exact p.ext_out fun i => by simpa using congrArg (bip.inr ≫ₐ ·) (h i)

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A : Room I C} {J : Type}

set_option backward.isDefEq.respectTransparency.types false in
theorem diag_knot {B} (a b : Row A B) (r : Col A B) :
    diag (knot _ _ a r) (knot _ _ b r) =
      knot A.twice B.twice (fun i => bip.map (a i) (b i)) r := by
  apply rows
  · rw [hi_diag]
    funext i j
    simp [hi,knot,chain_apply,Room.twice,tMap_seq_tMap]
  · rw [lo_diag]
    funext i j
    simp [lo,knot,chain_apply,Room.twice,tMap_seq_tMap]

namespace Strip

variable (s : Strip A J)

private def double : Strip A.twice J := ⟨fun i => twin (s.data i)⟩

private theorem double_inc (k) :
    s.double.inc k = diag (s.inc k) (s.inc k) :=
  (diag_knot (A := A) (B := s.rack) (fun i => (s.data i).incl k)
    (fun i => (s.data i).incl k) (fun _ => aid _)).symm

private theorem double_out (k) :
    s.double.out k = diag (s.out k) (s.out k) :=
  (diag_knot (A := s.rack) (B := A) (fun i => (s.data i).proj k)
    (fun i => (s.data i).proj k) (fun _ => aid _)).symm

private theorem double_cell (f : s.rack.End) (r c) :
    s.double.cell (s.rack.shear f) r c =
      diag (s.inc c ≫ₛ s.out r) (s.inc c ≫ₛ s.out r) +
        outL A ≫ₛ s.cell f r c ≫ₛ hi A := by
  have e : s.double.cell (s.rack.shear f) r c =
      diag (s.inc c) (s.inc c) ≫ₛ s.rack.shear f ≫ₛ diag (s.out r) (s.out r) :=
    congrArg₂ (fun a b => a ≫ₛ s.rack.shear f ≫ₛ b)
      (s.double_inc _) (s.double_out _)
  rw [e]
  apply Console.rows
  · simp [chain_add]
    rw [← assoc (hi A),hi_outL,zero_chain]
  · simp [chain_add,cell]
    rw [← assoc (lo A),lo_outL,id_chain]

end Strip

theorem Play.upper [Abel C] [Measured C] {m : Motion I C}
    {L δ : ℝ} (z : Play m L δ A)
    [Finite J] [Nonempty J] [LinearOrder J] (s : Strip A J)
    {f : s.rack.End} {g : A.End}
    (d : ∀ c, s.cell f c c = g) (u : ∀ c r, c < r → s.cell f r c = 0) :
    m.shear _ g ≤ m.shear _ f := by
  refine z.good.upper _ s.double.data _ (s.rack.shear f) z.twice.pos
    (auto_shear g) (auto_shear f) ⟨fun i j c => ?_,fun i j c r h => ?_⟩
  · have : s.double.cell (s.rack.shear f) c c = A.shear g := by
      rw [s.double_cell,s.matched,d,diag_id,shear_eq g]
    exact congrFun (congrFun this i) j
  · have : s.double.cell (s.rack.shear f) r c = 0 := by
      rw [s.double_cell,s.off h.ne,u c r h]
      simp [diag]
    exact congrFun (congrFun this i) j

end OAI.NumberTheory.Langlands.Recording.Console
