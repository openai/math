module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Print
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Rule


/-!
# Boards: arrangements on mounted prints
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {ι κ ν τ : Type}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable {d : I → Deck t}

structure Board [Ready t] (d : I → Deck t) (ι : Type) (X : World R U) where
  paper : Print X
  row (i : I) (j : ι) : Slat (d i) (paper.src i)

namespace Board

variable [Ready t] (p : Board d ι X)

/-- Pairing. -/
@[instance_reducible]
def pair (q : Board d κ Y) : Board d (ι ⊕ κ) (X ⊗ₒ Y) where
  paper := p.paper.pair q.paper
  row i := Sum.elim
    (fun j ↦ (p.row i j).map (inl ..))
    (fun j ↦ (q.row i j).map (inr ..))

@[instance_reducible]
def unit : Board d Empty (tUnit (World R U)) := ⟨.unit, fun _ ↦ Empty.elim⟩

@[instance_reducible]
def select (f : κ → ι) : Board d κ X := ⟨p.paper, fun i k ↦ p.row i (f k)⟩

def raw (r : Rule d ι) : p.paper.Cuts := fun i ↦ r.run i (p.row i)

lemma raw_clear (r : Rule d ι) (i) :
    (p.paper.src i).space.Clear (p.raw r i) :=
  r.clear i _ (p.paper.tick i).clear

/-- Print a rule. -/
def eval (r : Rule d ι) : Sb X :=
  (p.paper.exists_shows _ (p.raw_clear r)).choose

theorem shows (r : Rule d ι) : p.paper.Shows (p.eval r) (p.raw r) :=
  (p.paper.exists_shows _ (p.raw_clear r)).choose_spec

lemma mono : Monotone p.eval :=
  fun _ _ h ↦ (p.shows _).le (p.shows _) fun _ ↦ h _ _

lemma top : p.eval ⊤ = ⊤ :=
  (p.shows _).eq (.top _) fun _ ↦ rfl

lemma eval_select (f : κ → ι) (r : Rule d κ) :
    (p.select f).eval r = p.eval (r.relabel f) := rfl

variable (q : Board d κ Y)

lemma tensor_eval (r : Rule d ι) (s : Rule d κ) :
    (p.eval r).tensor (q.eval s) =
      (p.pair q).eval (r.relabel Sum.inl ⊓ s.relabel Sum.inr) := by
  apply ((p.shows r).pair (q.shows s)).eq ((p.pair q).shows _)
  intro i
  simp only [Print.both, raw, r.natural, s.natural]
  rfl

lemma tensor_left (r : Rule d ι) :
    (p.eval r).tensor ⊤ = (p.pair q).eval (r.relabel Sum.inl) := by
  rw [← q.top, tensor_eval, Rule.relabel_top, inf_top_eq]

lemma tensor_right (s : Rule d κ) :
    (⊤ : Sb X).tensor (q.eval s) = (p.pair q).eval (s.relabel Sum.inr) := by
  rw [← p.top, tensor_eval, Rule.relabel_top, top_inf_eq]

/-- Positional coherence between boards. -/
def Move (f : IsoA X Y) (e : ι ≃ κ) : Prop :=
  ∃ s, p.paper.Route q.paper f s ∧
    ∀ i j, (p.row i j).map (s i).emb = q.row i (e j)

namespace Move

variable {p q} {f : IsoA X Y} {e : ι ≃ κ}
variable {r : Board d ν Z} {s : Board d τ W}

lemma eval (m : p.Move q f e) (u : Rule d ι) :
    f.hom.push (p.eval u) = q.eval (u.relabel e) := by
  obtain ⟨_,g,h⟩ := m
  refine ((p.shows u).route g).eq (q.shows _) fun i ↦ ?_
  simp only [raw, u.natural, h]
  rfl

lemma refl (p : Board d ι X) : p.Move p (.refl _) (.refl _) :=
  ⟨_, .refl _, fun _ _ ↦ rfl⟩

lemma trans {g a} (m : p.Move q f e) (n : q.Move r g a) :
    p.Move r (f.trans g) (e.trans a) := by
  obtain ⟨s,m,h⟩ := m
  obtain ⟨z,n,k⟩ := n
  refine ⟨_, m.trans n, fun i j ↦ ?_⟩
  change ((p.row i j).map (s i).emb).map (z i).emb = _
  rw [h,k]; rfl

lemma symm (m : p.Move q f e) : q.Move p f.symm e.symm := by
  obtain ⟨s,m,h⟩ := m
  refine ⟨_, m.symm, fun i k ↦ ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective k
  rw [← h, e.symm_apply_apply]
  change (p.row i j).map ((s i).trans (s i).symm).emb = _
  rw [Iso.trans_symm]; rfl

lemma pair {g a} (m : p.Move q f e) (n : r.Move s g a) :
    (p.pair r).Move (q.pair s) (f.tensor g) (Equiv.sumCongr e a) := by
  obtain ⟨b,m,h⟩ := m
  obtain ⟨c,n,k⟩ := n
  refine ⟨_, m.pair n, fun i ↦ ?_⟩
  rintro (j|j)
  · change _ = (q.row i (e j)).map (inl ..)
    rw [← h]; rfl
  · change _ = (s.row i (a j)).map (inr ..)
    rw [← k]; rfl

lemma select (m : p.Move q f e) (l : ν → ι) (r : τ → κ) (a : ν ≃ τ)
    (h : ∀ i, e (l i) = r (a i)) :
    (p.select l).Move (q.select r) f a := by
  obtain ⟨_,m,h'⟩ := m
  refine ⟨_, m, fun i j ↦ ?_⟩
  change _ = q.row i (r (a j))
  rw [← h]
  exact h' ..

variable (p q r)

lemma assoc : ((p.pair q).pair r).Move (p.pair (q.pair r)) (tAssoc ..) (Equiv.sumAssoc ..) :=
  ⟨_, Print.Route.assoc p.paper q.paper r.paper, by rintro _ ((_ | _) | _) <;> rfl⟩

lemma braid : (p.pair q).Move (q.pair p) (tBraid ..) (Equiv.sumComm ..) :=
  ⟨_, Print.Route.braid p.paper q.paper, by rintro _ (_ | _) <;> rfl⟩

lemma lunit : (unit.pair p).Move p (tLUnit _) (Equiv.emptySum ..) :=
  ⟨_, Print.Route.lunit p.paper, by rintro _ (a | _); exact a.elim; rfl⟩

lemma runit : (p.pair unit).Move p (tRUnit _) (Equiv.sumEmpty ..) :=
  ⟨_, Print.Route.runit p.paper, by rintro _ (_ | a); rfl; exact a.elim⟩

end Move
end Board

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
