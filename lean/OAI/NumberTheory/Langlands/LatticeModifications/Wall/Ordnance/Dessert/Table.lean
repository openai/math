module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activated

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp WT Setting

variable {A : Ordnance S} {σ : Type} [Finite σ] {d : Dial S σ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelBase R]
  {i : R.I} {j a : ℕ} {q : Years S a A.floor}
  {α : (q.2.1.node i Unit).E} {x : (daily A d i q).cells}
  (r : (daily A d i q).Recipe j α x)

abbrev servePiece {k} (m : r.frame.Matches r.script j k) : Piece A d i q j :=
  ⟨r.place,r.script,k,m⟩

lemma loads_piece
    {P : A.D.Batch} {K : Finset ℤ} {t : ℤ} {Z : A.Rig} {z : (A.alcove d).shelf.Active Z}
    (l : r.offer.House P K t (A.alcove d) z) (n)
    {k} (m : r.frame.Matches r.script j k) :
    Loads (r.scan (n.2.val + t) (P.plaque n.1)) (Z := Z)
      (servePiece r m).tray.script (l n).load := by
  obtain ⟨h,u,g⟩ := (l n).booked True.intro
  refine ⟨h,u,?_⟩
  rw [g]
  exact pushes_leg (l n).leg _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
