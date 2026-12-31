module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power

/-!
# Lamp wages

A lamp used for positive economics. Costs before residualization
by the scalar. Thus all lengths genuine. Marker currency.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Filter
open scoped Ac

theorem Bench.sizeRank (B : Bench) : Spigot.IsRank B.rank where
  nonneg := B.rank_nonneg
  iso e := B.rank_eq (B.F.iso e)
  bip := B.rank_bip
  tensor := B.rank_tensor

namespace PIT.Lamp

variable {B : Bench} (p : Lamp B)

/-- Cut calculus usable. -/
structure Lit : Prop where
  sz {X : B.N} (A : p.Cut X) (Y : B.N) :
    (len _).sb (p.wr A Y) = (len _).sb A * B.rank Y
  sup {X : B.N} (A A' : p.Cut X) (Y : B.N) :
    p.wr (A ⊔ A') Y = p.wr A Y ⊔ p.wr A' Y
  push {X X' : B.N} (f : Mor X X') (A : p.Cut X) (Y : B.N) :
    (p.eval.map (f ▷ₐ Y)).push (p.wr A Y) = p.wr ((p.eval.map f).push A) Y
  post {X Y Y' : B.N} (A : p.Cut X) (g : Mor Y Y') :
    (p.eval.map (X ◁ₐ g)).push (p.wr A Y) ≤ p.wr A Y'
  assoc {X : B.N} (A : p.Cut X) (Y Z : B.N) :
    (p.eval.map (tAssoc X Y Z).hom).push (p.wr (p.wr A Y) Z) = p.wr A (Y ⊗ₒ Z)

variable {p}

def Lit.palet (l : p.Lit) : Palet B.N p.C where
  rank := B.rank
  isRank := B.sizeRank
  unit_rank := B.rank_unit
  W := p.eye.scale
  pos := p.eye.scale_pos
  ev := p.eval
  len_ev := p.eye.len_eval
  wr := p.wr
  sz := l.sz
  sup := l.sup
  push := l.push
  post := l.post
  assoc := l.assoc

def Lit.studio (l : p.Lit) : Pillar.Studio where
  N := B.N
  C := p.C
  g := l.palet

theorem wr_cylinder (h : p.eye.Rich) (w : p.eye.Power) {X}
    (A : p.Cut X) (Y : B.N) :
    p.wr A Y = w.cyl Y A := by
  classical
  have r : ∃ f : B.Arr X X, (p.eye.map f).range = A := by
    obtain ⟨g,hg⟩ := h.columns A A.incl
    obtain ⟨f,hf⟩ := h.onto (g ≫ₐ A.incl)
    exact ⟨f, by rw [hf, hg, A.range_incl]⟩
  rw [wr, dite_eq_left r]
  conv => rhs; arg 3; rw [← r.choose_spec, ← Mor.push_top]
  rw [w.cyl_push, w.cyl_top, Mor.push_top, p.eye.map_wr]

theorem lit_power (h : p.eye.Rich) (w : p.eye.Power) : p.Lit := by
  constructor
  all_goals intros; simp only [wr_cylinder h w]
  · apply w.cyl_sz
  · apply w.cyl_sup
  · rename_i f _ _
    rw [w.cyl_push]
    rw [p.eye.active.wr_passive f]
  · apply w.cyl_nat
  · apply w.cyl_assoc

end PIT.Lamp
namespace Pillar
variable {I : Type} {M : Machine I} {p : Lamps M}

/-- Inner length expenses as a function of the station. Cash is
the marker unit divided by the lamp factor. Choose positive clamp on bad years. -/
def costCash (s : Station I) (p : Lamps M) (m : I → Marker) : Cash s.U where
  unit i := let r := s.unit m i / (p i).factor
            if 0 < r then r else 1
  pos := Eventually.of_forall fun _ => by dsimp; split; assumption; exact one_pos

variable (M)
abbrev Button (Y : I → Tokens) := ∀ i : I, Spigot (M.V i (Y i))
variable {M}

/-- Axes spun independently; their physical StepOps are on a
common carrier. -/
def Plays (s : Station I) {n : ℕ} {Y : Fin n → I → Tokens}
    {E : Battery M} (f : ∀ j, StepOp (Y j) E) (x : ∀ j, Button M (Y j)) :=
  ∀ᶠ i in s.U.f,
    (Mirror.Mixer.mk (E i) (fun j => (f j).val i)).Runs
      (M.bench i).rank (fun j => x j i)

end Pillar
end OAI.NumberTheory.Langlands.LatticeModifications
