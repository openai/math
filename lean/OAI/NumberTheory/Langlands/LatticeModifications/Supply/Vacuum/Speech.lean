module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Coupled
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Couple

/-!
# Speaking through a dust term
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology

open scoped Ac
variable {N : Ac.{0}} [Tensor N]

/-- Core compatibility for coupling peels. -/
structure Compatible (F : Badges) (d : Cell Badge) (H J : Finset Badges) : Prop where
  cat : CatWords H d.G J
  sub : J ⊆ F.powerset

structure Raised (F : Badges) (d : Cell Badge) (X X' : Badges) : Prop where
  cat : CatWords X d.A X'
  fits : (Cell.mk X' d.G).Fits F

abbrev fieldProblem (w : Weave N Badge) (d : Cell Badge) (J : Finset Badges) (X' : Badges) :=
  w.problem X' J d.G

/-- Insert the d multiplier and project to one assignment. -/
def speak (w : Weave N Badge) {d : Cell Badge} (u : Spigot (w.v d))
    (H J : Finset Badges) (X X' : Badges) (s : Bits d.G) :
    Mor (w.term X H ⊗ₒ u.carrier) (w.term X' J ⊗ₒ u.carrier) :=
  Insert.one (w.mul ⟨X,H⟩ d ⟨X',J⟩) (u.val ≫ₐ w.coord d s ▷ₐ _)

def address (w : Weave N Badge) {d : Cell Badge} (u : Spigot (w.v d))
    (H J : Finset Badges) (X X' : Badges) :
    Mor (w.term X H ⊗ₒ u.carrier) ((fieldProblem w d J X').col ⊗ₒ u.carrier) :=
  bipro.liftWr (speak w u H J X X')

structure Speech (F : Badges) (c : Cost N) (w : Weave N Badge)
    (d : Cell Badge) (H J : Finset Badges) : Prop where
  null {X X'} : Raised F d X X' →
    (fieldProblem w d J X').null c = null w c (raised X d)
  loss {X X'} : Raised F d X X' → ∀ u,
    c.loss (speak w u H J X X' (Bits.top d.G)) = c.loss (w.gate X d u)
  zero {X X'} : Raised F d X X' → ∀ u : Spigot (w.v d),
    address w u H J X X' ≫ₐ (fieldProblem w d J X').d ▷ₐ _ = 0
  speak_emit {X X' Y Y' i} : Raised F d X X' → Raised F d Y Y' →
    CatWords X i Y → i ∈ H → ∀ k (u : Spigot (w.v d)) s,
      speak w u H J X X' s ≫ₐ w.emit X' Y' J i k ▷ₐ _ =
      w.emit X Y H i k ▷ₐ _ ≫ₐ speak w u H J Y Y' s

/-- Algebra prerequisites for coupling. -/
structure Echo (F : Badges) (c : Cost N) (w : Weave N Badge) : Prop where
  speech {d H J} : Compatible F d H J → Speech F c w d H J

  commute {A B D i j Z H} : CatWords A i B → CatWords A j D →
    CatWords B j Z → CatWords D i Z → Z ⊆ F →
    H ⊆ F.powerset → i ∈ H → j ∈ H → i ≠ j → ∀ k l,
      w.emit A B H i k ≫ₐ w.emit B Z H j l =
      w.emit A D H j l ≫ₐ w.emit D Z H i k
  loss {H i} : H ⊆ F.powerset → i ∈ H → ∀ X Y k,
    c.loss (w.emit X Y H i k) = c.loss (w.emit X Y {i} i k)


open scoped Ac

variable {F X Y X' Y' i : Badges} {H J : Finset Badges}
  {d : Cell Badge} {c : Cost N} {w : Weave N Badge}

variable {V E : Type}

/-- Graph carrier coordinates for coupling. -/
structure Scoreboard (V E : Type) where
  X : V → Badges
  Y : E → Badges
  X' : V → Badges
  Y' : E → Badges
  src : E → Bool → V
  inc : E → Bool → Badges
  idx : E → Bool → Bool

namespace Scoreboard
variable (g : Scoreboard V E)

structure Plays (F : Badges) (d : Cell Badge) (H : Finset Badges) : Prop where
  x : ∀ v, Raised F d (g.X v) (g.X' v)
  y : ∀ e, Raised F d (g.Y e) (g.Y' e)
  cat : ∀ e k, CatWords (g.X (g.src e k)) (g.inc e k) (g.Y e)
  inc : ∀ e k, g.inc e k ∈ H

abbrev problem (w : Weave N Badge) (H : Finset Badges) : Problem N V E where
  X v := w.term (g.X v) H
  Y e := w.term (g.Y e) H
  src := g.src
  leg e k := w.emit _ _ H (g.inc e k) (g.idx e k)

abbrev leg (w : Weave N Badge) (J : Finset Badges) (e : E) (k : Bool) :=
  w.emit (g.X' (g.src e k)) (g.Y' e) J (g.inc e k) (g.idx e k)

abbrev layer (w : Weave N Badge) (H J : Finset Badges) (d : Cell Badge) :
    Layer (g.problem w H) where
  v x := (fieldProblem w d J (g.X' x)).col
  y e := w.term (g.Y' e) J
  leg e k := bipro.proj _ (Bits.top _) ≫ₐ g.leg w J e k

variable [Fintype V] [Fintype E] {g} {M L : N}

/-- Test maps on vertex × d assignments. -/
theorem coupled (st : Stock F c w) (echo : Echo F c w)
    (h : Compatible F d H J) (p : g.Plays F d H)
    (u : Spigot (w.v d)) (rank : c.rank u.carrier = 1) (t : Mor M L)
    (r : ∀ v, Bits d.G → Mor M (w.term (g.X' v) J))
    (hf : ∀ v (z : Pair d.G),
      Via t (r v z.lo ≫ₐ w.emit _ (g.X' v ∪ z.j) J z.j false -
        r v z.hi ≫ₐ w.emit _ _ J z.j true))
    (hg : ∀ e, Via t (r _ (Bits.top _) ≫ₐ g.leg w J e false -
        r _ (Bits.top _) ≫ₐ g.leg w J e true)) :
    c.loss t ≤ (g.problem w H).null c + (∑ v, gain w c d (g.X v)) +
      (∑ e, c.loss (w.gate (g.Y e) d u)) + c.loss (bipro.lift fun v => bipro.lift (r v)) := by

  let sp := echo.speech h
  let m := st.workshop.toMeter
  have n (v) : gain w c d (g.X v) =
      c.loss (fieldProblem w d J (g.X' v)).d - c.rank (w.term (g.X v) H) := by
    rw [gain,←sp.null (p.x v),m.rank_tensor,st.light H (h.cat.left.trans h.sub),mul_one]; rfl
  rw [sum_congr rfl (fun v _ => n v),sum_congr rfl (fun e _ => (sp.loss (p.y e) u).symm)]
  refine Layer.coupled (g:=g.layer w H J d)
    (fun v => address w u H J _ _) _ m rank _
    (fun v => sp.zero (p.x v) _) ?_ _ (fun v => via_problem _ _ (hf v)) ?_
  · intro e k
    simp only [layer,address]
    erw [wr_seq,←Mor.seq_assoc,bipro.liftWr_proj]
    exact sp.speak_emit (p.x _) (p.y e) (p.cat e k) (p.inc e k) _ _ _
  · intro e
    simp only [layer]
    erw [←Mor.seq_assoc,bipro.lift_proj,←Mor.seq_assoc (bipro.lift _),bipro.lift_proj]
    exact hg e

end Scoreboard

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
