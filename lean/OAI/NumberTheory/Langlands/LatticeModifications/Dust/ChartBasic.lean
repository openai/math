module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
public import OAI.NumberTheory.Langlands.TFun.Bridle

/-!
# Matrix transport for binary dust

In particular, projects the ambient matrices down to the ordinary quotient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open TFun
open scoped Ac

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {F : TFun K N}
variable {α : Type} {m : Mill K α} {n : Mill N α}

namespace Mill

structure Link (m : Mill K α) (n : Mill N α) (F : TFun K N) where
  base (A) : Mor (F (m.b.v A)) (n.b.v A)
  car (H) : Mor (F (m.car H)) (n.car H)

namespace Link

variable (x : Link m n F)

def double (j) := F.bipWire (x.base j) (x.base j)

def term (A H) : Mor (F (m.term A H)) (n.term A H) :=
  F.pairWire (x.base A) (x.car H)

def terms {ι : Type} [Finite ι] (H) (A : ι → Finset α) :
    Mor (F (bipro fun i => m.term (A i) H)) (bipro fun i => n.term (A i) H) :=
  F.sumWire fun i => x.term (A i) H

def Mul (A B C) :=
  F.Matches (F.pairWire (x.base A) (x.base B)) (x.base C)
    (m.b.mul A B C) (n.b.mul A B C)

def Turn (H j) :=
  F.Matches (x.car H) (F.pairWire (x.double j) (x.car H))
    (m.r.turn H j) (n.r.turn H j)

def Emit (A B H j k) :=
  F.Matches (x.term A H) (x.term B H) (m.emit A B H j k) (n.emit A B H j k)

theorem turn {H j} (h : x.Turn H j) (k) :
    F.Matches (x.car H) (x.term j H) (m.turn H j k) (n.turn H j k) := by
  have p : F.Matches (x.double j) (x.base j) (m.proj j k) (n.proj j k) := by
    cases k
    · exact Matches.fst ..
    · exact Matches.snd ..
  exact Matches.seq h (p.wr (x.car H))

theorem emit {A B H j} (h : x.Turn H j) (b : x.Mul A j B) (k) : x.Emit A B H j k :=
  ((x.turn h k).wl (x.base A)).seq ((Matches.assoc ..).inv.seq (Matches.wr b (x.car H)))

variable [DecidableEq α]

def col (A H G) : Mor (F (m.problem A H G).col) (n.problem A H G).col :=
  x.terms H (fun _ : Bits G => A)

def row (A H G) : Mor (F (m.problem A H G).row) (n.problem A H G).row :=
  x.terms H (fun e : Pair G => A ∪ e.j)

theorem d {A H G} (h : ∀ j ∈ G, ∀ k, x.Emit A (A ∪ j) H j k) :
    F.Matches (x.col A H G) (x.row A H G)
      (m.problem A H G).d (n.problem A H G).d := by
  apply Matches.sumLift
  intro e
  exact ((Matches.proj F (fun _ => x.term A H) e.lo).seq (h _ e.mates.mem false)).sub
    ((Matches.proj F (fun _ => x.term A H) e.hi).seq (h _ e.mates.mem true))

theorem stack {A H G j}
    (h : ∀ y ∈ G, ∀ k, x.Emit (A ∪ j) (A ∪ j ∪ y) H y k)
    (h' : ∀ y ∈ G, x.Emit (A ∪ y) (A ∪ j ∪ y) H j false) :
    F.Matches (F.bipWire (x.col (A ∪ j) H G) (x.row A H G)) (x.row (A ∪ j) H G)
      (m.stack A H G j) (n.stack A H G j) := by
  apply (x.d h).desc
  exact Matches.sumMap fun e => h' _ e.mates.mem

variable {ι : Type} [Finite ι]

def squareCol (A H) (j : ι → Finset α) :
    Mor (F (m.square A H j).col) (n.square A H j).col :=
  x.terms H (fun i => A ∪ j i)

def squareRow (A H) (j : ι → Finset α) :
    Mor (F (m.square A H j).row) (n.square A H j).row :=
  x.terms H (fun e : Edge ι => A ∪ j e.lo ∪ j e.hi)

theorem square {A H} {j : ι → Finset α}
    (h : ∀ i l, i ≠ l → x.Emit (A ∪ j i) (A ∪ j i ∪ j l) H (j l) false) :
    F.Matches (x.squareCol A H j) (x.squareRow A H j)
      (m.square A H j).d (n.square A H j).d := by
  apply Matches.sumLift
  intro e
  have t : x.Emit (A ∪ j e.hi) (A ∪ j e.lo ∪ j e.hi) H (j e.lo) false := by
    rw [Finset.union_assoc, Finset.union_comm (j e.lo), ← Finset.union_assoc]
    exact h _ _ (Ne.symm e.ne)
  exact ((Matches.proj F (fun s => x.term (A ∪ j s) H) e.lo).seq (h _ _ e.ne)).sub ((Matches.proj F (fun s => x.term (A ∪ j s) H) e.hi).seq t)

end Link
end Mill

namespace Chart

variable {M : Mill K Badge} (g : Chart M F)

/-- Projection data for the ambient mill. -/
def link : M.Link g.mill F where
  base := g.π
  car := fun _ => aid _

theorem turn (H j) : g.link.Turn H j := by
  exact (Mor.aid_seq _).symm

namespace Quotient

variable {g} {B : Badges} (q : g.Quotient B)
include q

theorem mul_link {A D E} (h : CatWords A D E) (b : E ⊆ B) : g.link.Mul A D E := by
  change F.map _ ≫ₐ g.π E = ((F.mul ..).inv ≫ₐ g.π A ⊗ₐ g.π D) ≫ₐ _
  erw [Mor.seq_assoc, ← q.mul h b]
  simp [Book.map]

theorem emit_link {A E j} (h : CatWords A j E) (b : E ⊆ B) (H k) : g.link.Emit A E H j k :=
  g.link.emit (g.turn ..) (q.mul_link h b) k

theorem emit {A E j} (h : CatWords A j E) (b : E ⊆ B) (H k) :
    F.map (M.emit A E H j k) ≫ₐ g.termπ E H =
      g.termπ A H ≫ₐ g.mill.emit A E H j k :=
  q.emit_link h b H k

theorem problem {A G} (h : (Cell.mk A G).Fits B) (H) :
    F.map (M.problem A H G).d ≫ₐ g.link.row A H G =
      g.link.col A H G ≫ₐ (g.mill.problem A H G).d :=
  g.link.d (fun _ hj k => q.emit_link ⟨h.apart hj,rfl⟩
    (Finset.union_subset h.sub (Finset.mem_powerset.mp (h.grains hj))) H k)

theorem test {c : Cell Badge} (h : c.Fits B) :
    g.test c = (g.col c).down ≫ₐ (g.mill.cell c).d :=
  q.problem h c.G

theorem stack {A j G} (h : (Cell.mk A (insert j G)).Fits B)
    (d : ∀ y ∈ G, Disjoint j y) (H) :
    F.map (M.stack A H G j) ≫ₐ g.link.row (A ∪ j) H G =
      F.bipWire (g.link.col (A ∪ j) H G) (g.link.row A H G) ≫ₐ g.mill.stack A H G j := by
  have jm := Finset.mem_insert_self j G
  have sub y (hy : y ∈ G) : A ∪ j ∪ y ⊆ B :=
    Finset.union_subset (Finset.union_subset h.sub (Finset.mem_powerset.mp (h.grains jm)))
      (Finset.mem_powerset.mp (h.grains (Finset.mem_insert_of_mem hy)))
  refine g.link.stack (fun y hy k => q.emit_link ?_ (sub y hy) H k)
    (fun y hy => q.emit_link ?_ (sub y hy) H _)
  · exact ⟨Finset.disjoint_union_left.mpr
      ⟨h.apart (Finset.mem_insert_of_mem hy), d y hy⟩, rfl⟩
  · refine ⟨Finset.disjoint_union_left.mpr ⟨h.apart jm,(d y hy).symm⟩, ?_⟩
    rw [Finset.union_assoc, Finset.union_comm y, ← Finset.union_assoc]

theorem square {ι : Type} [Finite ι] {j : ι → Badges} {A}
    (hs : A ⊆ B) (hj : ∀ i, j i ⊆ B) (d : ∀ i, Disjoint A (j i))
    (p : Pairwise (Function.onFun Disjoint j)) (H) :
    F.map (M.square A H j).d ≫ₐ g.link.squareRow A H j =
      g.link.squareCol A H j ≫ₐ (g.mill.square A H j).d :=
  g.link.square (fun _ _ ne => q.emit_link
    ⟨Finset.disjoint_union_left.mpr ⟨d _, p ne⟩,rfl⟩
    (Finset.union_subset (Finset.union_subset hs (hj _)) (hj _)) H _)

end Quotient
end Chart

namespace Slice.Split

variable {C : Ac} {X : C} {s : Slice X}

theorem wr [Tensor C] (h : s.Split) (Z) : (s.wr Z).Split := by
  change s.up ▷ₐ Z ≫ₐ s.down ▷ₐ Z = _
  rw [← wr_seq]
  exact (congrArg (· ▷ₐ Z) h).trans (tMap_aid ..)

theorem move {Y} (h : s.Split) (e : IsoA X Y) : (s.move e).Split := by
  simpa [Split, Slice.move] using h

theorem bipros {ι : Type} [Finite ι] {X : ι → C} {s : ∀ i, Slice (X i)}
    (h : ∀ i, (s i).Split) : (Slice.bipros s).Split := by
  simp only [Split] at h
  simp [Split, Slice.bipros, bipro.map_seq_map, h]

end Slice.Split

namespace Chart

variable {M : Mill K Badge} {g : Chart M F}
variable {ι : Type} [Finite ι]

theorem termsπ_proj (g : Chart M F) (A : ι → Badges) H i :
    g.termsπ H A ≫ₐ bipro.proj _ i = F.map (bipro.proj _ i) ≫ₐ g.termπ (A i) H :=
  (Matches.proj F (fun i => g.termπ (A i) H) i).eq.symm

theorem terms_up_proj (g : Chart M F) (A : ι → Badges) H i :
    (g.terms H A).up ≫ₐ F.map (bipro.proj _ i) =
      bipro.proj (fun i => (g.term (A i) H).v) i ≫ₐ (g.term (A i) H).up := by
  simp [terms, Slice.move, Slice.bipros]

theorem coord (g : Chart M F) (c) (s) :
    g.weave.coord c s =
      (g.signed c).up ≫ₐ F.map (bipro.proj _ s) ≫ₐ g.termπ c.A c.G := by
  change ((g.signed c).up ≫ₐ g.termsπ c.G (fun _ : Bits c.G => c.A)) ≫ₐ _ = _
  erw [Mor.seq_assoc, termsπ_proj]
  rfl

namespace Quotient

variable {B} (q : g.Quotient B)
include q

theorem term {A} (a : A ⊆ B) (H) : (g.term A H).Split :=
  ((q.split a).wr _).move _

theorem terms {A : ι → Badges} (a : ∀ i, A i ⊆ B) (H) : (g.terms H A).Split :=
  (Slice.Split.bipros fun i => q.term (a i) H).move _

theorem col {c : Cell Badge} (a : c.A ⊆ B) : (g.col c).Split :=
  q.terms (fun _ => a) c.G

theorem row {c : Cell Badge} (h : c.Fits B) : (g.row c).Split :=
  q.terms (fun e : Pair c.G => Finset.union_subset h.sub
    (Finset.mem_powerset.mp (h.grains e.mates.mem))) c.G

end Quotient
end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Dust

