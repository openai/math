module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Flute.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Notice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport

/-! Boarding flutes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {T : Type}

section
omit [Serre.Available]
variable {M : Machine I} {W : Hedge M} {v w : Grain M.N}

theorem loaded {p} (g : W.Grown v) (t : Trim W.st.U p) :
    W.Grown (load p v) where
  usage := g.usage
  width := g.width
  bound := Funded.tensor (x := v.aux) g.bound t

end

variable {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}

theorem garden_legal {v w} {f : Shoot (x.machine m) v w} (e : v.ag = w.ag)
    (u : f.tape.Uses U (x.garden U F m).region) :
    (x.garden U F m).Legal f where
  width := .of_forall fun i => (congrArg (fun x : Aglet I => x.year i) e).le
  supports := (shoot_uses f).mp u
  accepts := .of_forall fun _ => trivial

namespace Flute
variable {l : Filter T} {H : Heart}
variable {a : Flute x U F m l H} {R R' : Region (x.machine m)}

theorem boards
    (k : ∀ ⦃v w⦄ ⦃f : Shoot (x.machine m) v w⦄, (x.garden U F m).Legal f → a.ok f) :
    a.Boards (x.garden U F m).region :=
  fun _ _ _ e u => k (garden_legal e u)

theorem Boards.mono (h : a.Boards R') (e : ∀ᶠ i in U.f, R i ≤ R' i) : a.Boards R :=
  fun _ _ _ g u => h g (u.mono e)

theorem Boards.permit (h : a.Boards R) : a.tube.Permit R where
  plant t g := loaded g t
  ok e u := h e u

