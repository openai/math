module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport

/-!
# Challenge preview at unit gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open bipro

variable {I J K : Type}

section
variable {C : Ac.{0}} [Abel C] {X X' : C} {Y Y' : J → C} {Z Z' : K → C}
  [Finite J] [Finite K]

/-- The cut in which solutions are sought. -/
def solCut (f : ∀ k, Mor X (Z k)) (g : ∀ k j, Mor (Y j) (Z k))
    (H : ∀ j, Sb (Y j)) (L : ∀ k, Sb (Z k)) : Sb X :=
  (lift f).pull ((matrix g).push (Sb.prodPi H) ⊔ Sb.prodPi L)

variable {f : ∀ k, Mor X (Z k)} {g : ∀ k j, Mor (Y j) (Z k)}
  {f' : ∀ k, Mor X' (Z' k)} {g' : ∀ k j, Mor (Y' j) (Z' k)}

theorem top_solCut :
    ⊤ ≤ solCut f g (fun _ => ⊤) (fun _ => ⊥) ↔ (lift f).range ≤ (matrix g).range := by
  rw [solCut, ← Mor.push_le_iff]
  simp

theorem sq_solCut
    (a : Sq X X') (b : ∀ j, Sq (Y j) (Y' j)) (c : ∀ k, Sq (Z k) (Z' k))
    (h : ∀ k, a.Square (c k) (f k) (f' k))
    (h' : ∀ k j, (b j).Square (c k) (g k j) (g' k j)) :
    a.hi ≤ solCut f g (fun j => (b j).hi) (fun k => (c k).lo) ↔
      (lift f').range ≤ (matrix g').range := by
  rw [← (lift f').push_top, ← (matrix g').push_top,
    (Sq.prodPi_lift c a h).push_le_iff, (Sq.prodPi_matrix b c h').pull_push, solCut,
    ← Mor.push_le_iff, Sq.pull_top, Sq.pull_top, Sq.prodPi_hi, Sq.prodPi_lo]

end

namespace Fuse

open Seam

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] {D : Ac.{0}} [Abel D]
  (F : Fuse C D) [Finite J] [Finite K]

theorem cut_solution {X : ∀ i, C i} {Y : ∀ i, J → C i} {Z : ∀ i, K → C i}
    (f : ∀ i k, Mor (X i) (Z i k)) (g : ∀ i k j, Mor (Y i j) (Z i k))
    (H : ∀ i j, Sb (Y i j)) (L : ∀ i k, Sb (Z i k)) :
    F.cut (fun i => solCut (f i) (g i) (H i) (L i)) =
      solCut (fun k => F.map (fun i => f i k)) (fun k j => F.map (fun i => g i k j))
        (fun j => F.cut (fun i => H i j)) (fun k => F.cut (fun i => L i k)) := by
  let a := F.link X
  let b (j) := F.link (fun i => Y i j)
  let c (k) := F.link (fun i => Z i k)
  apply (F.cut_cut _).eq
  refine (arrow_lift c a (fun _ => F.arrow_map _)).pull
    (((arrow_matrix b c (fun _ _ => F.arrow_map _)).push
      (cut_prodPi _ (fun _ => F.cut_cut _))).sup (cut_prodPi _ (fun _ => F.cut_cut _)))

end Fuse

theorem af_ranges {C D : Ac.{0}} [Abel C] [Abel D] [Finite J] [Finite K]
    {F : AF C D} (h : F.Exact) (hf : F.Faithful) {X : C} {Y : J → C} {Z : K → C}
    (f : ∀ k, Mor X (Z k)) (g : ∀ k j, Mor (Y j) (Z k)) :
    (lift f).range ≤ (matrix g).range ↔
      (lift (fun k => F.map (f k))).range ≤ (matrix (fun k j => F.map (g k j))).range := by
  have e := (Fuse.single h).cut_solution (fun _ => f) (fun _ => g) (fun _ _ => ⊤) (fun _ _ => ⊥)
  simp only [Fuse.single_cut, AF.sub_top, AF.sub_bot] at e
  rw [← top_solCut, ← hf.sub_le_sub, e, F.sub_top, top_solCut]
  rfl

variable {M : Machine I} {D : Type} [AddCommGroup D] {t : Term I D}

structure Passage.Visit (a : Passage M D) (P : Sheet M.N D → Prop)
    (c : Challenge M t) (y : Sheet M.N D) : Prop where
  start : P (y*t.sheet M)
  port (j) : P (y*c.port j)
  dest (k) : P (y*c.dest k)
  aim (k) : a.pass false (y*t.sheet M) (y*c.dest k) ((c.aim k).wl y.box)
  via (j k) : a.pass false (y*c.port j) (y*c.dest k) ((c.via j k).wl y.box)

section
variable {U : UFrame I} {C : Ac.{0}} [Abel C]

def Screen.solves (S : Screen M D U C) (c : Challenge M t) (y : Sheet M.N D) :=
  S.cut (y*t.sheet M) false ≤ solCut
    (fun k => S.map ((c.aim k).wl y.box))
    (fun k j => S.map ((c.via j k).wl y.box))
    (fun j => S.cut (y*c.port j) false)
    (fun k => S.cut (y*c.dest k) true)

theorem Monitor.solved {S : Screen M D U C} {r : Reader M D} {a : Passage M D} {P}
    (m : Monitor S r a P) {c : Challenge M t} {x : Context M D}
    (v : a.Visit P c x.sheet) :
    c.Solved r x ↔ S.solves c x.sheet := by
  simp only [Challenge.Solved]
  rw [af_ranges m.exact m.faithful,
    ← sq_solCut (m.sq v.start) (fun j => m.sq (v.port j)) (fun k => m.sq (v.dest k))
      (fun k => m.square _ _ (v.aim k)) (fun k j => m.square _ _ (v.via j k))]
  simp only [m.hi, m.lo]
  rfl

end

variable [Serre.Available.{0}]

namespace Office

variable {o : Office M D} {s : Station I} {c : Challenge M t} {y : Sheet M.N D}

theorem solves_iff (start : o.Rules s (y*t.sheet M)) (port : ∀ j, o.Rules s (y*c.port j))
    (dest : ∀ k, o.Rules s (y*c.dest k)) {u h l}
    (vu : Receipts.Valid s.U u) (vh : ∀ j, Receipts.Valid s.U (h j))
    (vl : ∀ k, Receipts.Valid s.U (l k)) :
    (o.screen s).solves c y ↔
      Subtle s o.lamp (o.slice (y*t.sheet M) false u) (c.solution o y h l) := by
  rw [subtle_iff_air]
  simp only [Screen.solves, screen]
  rw [← start.airClaim_eq _ vu, ← funext (fun j => (port j).airClaim_eq false (vh j)),
    ← funext (fun k => (dest k).airClaim_eq true (vl k))]
  rw [show (air s o.lamp).fuse.cut (c.solution o y h l) = _ from
    (air s o.lamp).fuse.cut_solution
      (fun i k => o.map ((c.aim k).wl y.box) i)
      (fun i k j => o.map ((c.via j k).wl y.box) i)
      (fun i j => o.slice _ _ (h j) i)
      (fun i k => o.slice _ _ (l k) i)]
  rfl

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
