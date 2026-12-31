module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
public import OAI.NumberTheory.Langlands.Probe.CurryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# A joint reel on paired axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

namespace Zipper

open _root_.CategoryTheory Probe PIT

variable {I σ D ι : Type} [Finite σ] [AddCommGroup D]
variable {M : Machine I} {d : σ → ℕ}

variable (A B : Atlas M d)
variable (e : Edict M D ι) (θ : σ → ℚ →+ Entry I D) (s : Lab.Stencil σ ι)
variable {x y : σ → ℚ} {a b c : σ ⊕ σ → ℚ}


/-- Two passive Atlas rulers with disjoint footprints. -/
structure Couple : Prop where
  left : A.Ready e 0 θ s
  right : B.Ready e 0 θ s
  uses_left {x y : σ → ℚ} (f : bundle d x ⟶ bundle d y) : (A.arrow f).Uses e.st.U (fun _ => ⊥)
  uses_right {x y : σ → ℚ} (f : bundle d x ⟶ bundle d y) : (B.arrow f).Uses e.st.U (fun _ => ⊥)
  disjoint : ∀ᶠ i in e.st.U.f, Disjoint (A.whole i) (B.whole i)
  basic : e.Basic

abbrev fst (a : σ ⊕ σ → ℚ) := a ∘ Sum.inl
abbrev snd (a : σ ⊕ σ → ℚ) := a ∘ Sum.inr
abbrev both (d : σ → ℕ) := Sum.elim d d

abbrev box (a : σ ⊕ σ → ℚ) := (A.box (fst a)).mul (B.box (snd a))

def cross (m : Monom (both d) a b) : MX M (box A B a) (box A B b) :=
  ((A.arrow (AxisSum.fst m).edge).wr _).seq
    ((B.arrow (AxisSum.snd m).edge).wl _)

def arrow : (bundle (both d) a ⟶ bundle (both d) b) →ₗ[ℚ] MX M (box A B a) (box A B b) :=
  (Finsupp.linearCombination ℚ (cross A B)).comp Line.coeff.toLinearMap

lemma arrow_edge (m : Monom (both d) a b) :
    arrow A B m.edge = cross A B m := by
  simp [arrow]


namespace Couple
variable {A B e θ s} (h : Couple A B e θ s)

private lemma smul {p q : PIT.Batch M.N} {U : UFrame I}
    {f g : MX M p q} (k : f.Same U g) (c : ℚ) : (c • f).Same U (c • g) := by
  filter_upwards [k] with i h j
  rw [MX.smul_val, MX.smul_val, h]

include h

lemma lineL (f : bundle d x ⟶ bundle d y) (z : σ → ℚ) :
    (arrow (a := Sum.elim x z) (b := Sum.elim y z) A B ((AxisSum.lineL d d z).map f)).Same
      e.st.U ((A.arrow f).wr (B.box z)) := by
  induction f using Line.induction with
  | zero => erw [Functor.map_zero, map_zero, map_zero, MX.wr_zero]; rfl
  | add _ _ hi hj => erw [Functor.map_add, map_add, map_add, MX.wr_add]; exact hi.add hj
  | smul _ _ hi => erw [Functor.map_smul, map_smul, map_smul, MX.wr_smul]; exact smul hi _
  | edge m =>
    rw [AxisSum.lineL_edge, arrow_edge]
    change (((A.arrow m.edge).wr _).seq ((B.arrow (Monom.id d z).edge).wl _)).Same _ _
    rw [Monom.edge_id]
    exact (MX.Same.seq (.refl _) ((h.right.id z).wl _)).trans (by rw [MX.wl_id, MX.seq_id])


lemma lineR (f : bundle d x ⟶ bundle d y) (z : σ → ℚ) :
    (arrow (a := Sum.elim z x) (b := Sum.elim z y) A B ((AxisSum.lineR d d z).map f)).Same
      e.st.U ((B.arrow f).wl (A.box z)) := by
  induction f using Line.induction with
  | zero => erw [Functor.map_zero, map_zero, map_zero, MX.wl_zero]; rfl
  | add _ _ hi hj => erw [Functor.map_add, map_add, map_add, MX.wl_add]; exact hi.add hj
  | smul _ _ hi => erw [Functor.map_smul, map_smul, map_smul, MX.wl_smul]; exact smul hi _
  | edge m =>
    rw [AxisSum.lineR_edge, arrow_edge]
    change (((A.arrow (Monom.id d z).edge).wr _).seq ((B.arrow m.edge).wl _)).Same _ _
    rw [Monom.edge_id]
    exact (MX.Same.seq ((h.left.id z).wr _) (.refl _)).trans (by rw [MX.wr_id, MX.id_seq])

lemma id (a : σ ⊕ σ → ℚ) :
    (arrow A B (𝟙 (bundle (both d) a))).Same e.st.U (.id _ _) := by
  rw [← Monom.edge_id, arrow_edge]
  change (((A.arrow (Monom.id d (fst a)).edge).wr _).seq
    ((B.arrow (Monom.id d (snd a)).edge).wl _)).Same _ _
  rw [Monom.edge_id, Monom.edge_id]
  exact (MX.Same.seq ((h.left.id _).wr _) ((h.right.id _).wl _)).trans (by
    rw [MX.wr_id, MX.wl_id, MX.id_seq])


lemma uses (f : bundle (both d) a ⟶ bundle (both d) b) :
    (arrow A B f).Uses e.st.U (fun _ => ⊥) := by
  induction f using Line.induction with
  | zero => rw [map_zero]; exact MX.uses_zero
  | add _ _ hi hj => rw [map_add]; exact hi.add hj
  | smul _ _ hi => rw [map_smul]; exact hi.smul _
  | edge m =>
    rw [arrow_edge]
    exact ((h.uses_left _).wr _).seq ((h.uses_right _).wl _)

lemma seq (f : bundle (both d) a ⟶ bundle (both d) b)
    (g : bundle (both d) b ⟶ bundle (both d) c) :
    (arrow A B (f ≫ g)).Same e.st.U ((arrow A B f).seq (arrow A B g)) := by
  induction f using Line.induction with
  | zero => rw [Limits.zero_comp, map_zero, map_zero, MX.zero_seq]
  | add _ _ hi hj => rw [Preadditive.add_comp, map_add, map_add, MX.add_seq]; exact hi.add hj
  | smul _ _ hi => rw [Linear.smul_comp, map_smul, map_smul, MX.smul_seq]; exact smul hi _
  | edge m =>
    induction g using Line.induction with
    | zero => rw [Limits.comp_zero, map_zero, map_zero, MX.seq_zero]
    | add _ _ hi hj => rw [Preadditive.comp_add, map_add, map_add, MX.seq_add]; exact hi.add hj
    | smul _ _ hi => rw [Linear.comp_smul, map_smul, map_smul, MX.seq_smul]; exact smul hi _

    | edge n =>
      rw [← Monom.edge_comp, arrow_edge, arrow_edge, arrow_edge]
      let x := AxisSum.fst m
      let y := AxisSum.snd m
      let z := AxisSum.fst n
      let w := AxisSum.snd n
      change (((A.arrow (x.comp z).edge).wr _).seq
        ((B.arrow (y.comp w).edge).wl _)).Same _ _
      rw [Monom.edge_comp, Monom.edge_comp]
      refine (MX.Same.seq ((h.left.seq _ _).wr _) ((h.right.seq _ _).wl _)).trans ?_
      rw [MX.wr_seq, MX.wl_seq, MX.assoc, ← MX.assoc ((A.arrow z.edge).wr _)]
      have k := (h.uses_left z.edge).interchange (h.uses_right y.edge)
        (.of_forall fun _ => disjoint_bot_left)
      refine (MX.Same.seq (.refl _) (k.seq (.refl _))).trans ?_
      unfold cross
      rw [MX.assoc, MX.assoc]

end Couple
end Zipper

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
