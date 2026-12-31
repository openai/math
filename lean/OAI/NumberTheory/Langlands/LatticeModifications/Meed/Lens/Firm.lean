module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens.Loci
public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Strict

/-! # License for strict lenses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse _root_.CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n}

namespace Lens
variable [PerfectRing k p]
  {F : Lens p X n} {M N : s.Lat}
  {D b : ℕ}

/-- N realizes forward Frobenius on M. -/
def Shows (F : Lens p X n) (M N : s.Lat) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A), N.atPt x = F.next M x

omit [PerfectRing k p] in
lemma Shows.pull (h : F.Shows M N) {Y : Space k} {H : GD Y} {f : Y ⟶ X}
    (u : H.Map G f) :
    (F.pull f).Shows (M.pull u) (N.pull u) :=
  fun _ _ y => h (f.app y)

variable (T : IntegralRelPic p k)
  [PerfectLocal p X] [PerfectLocal p G.arr]
  [IntegralRelPicAPI p k] [FlagAPI] [ProperDescent k]

lemma Strict.firm (model : Hasse.Action.ModelAPI p k)
    (h : F.Strict s) (ok : F.Shows M N) (near : M.Near N)
    (hq : F.Margin M D b) (hn : 0 < n) (hc : 2*b < p^D) {σ : Sig b n}
    (op : IsOpen (F.locus M D σ)) :
    EPic.Cut ((2*exponent (p^D) n) • T.get M N) (F.locus M D σ) := by
  have e : (h.roll 1).back N = M := by
    refine GhostSystem.Lat.ext fun _ _ x => ?_
    change reach (F.mat x) (N.atPt x) 1 = _
    rw [ok x, next, reach_ahead]
  have bd := (h.roll 1).back_near near.symm
  rw [e] at bd
  have sq : (h.roll 1).back ((h.roll D).back M) = (h.roll D).back ((h.roll 1).back M) :=
    GhostSystem.Lat.ext fun _ _ x => (reach_comm (F.mat x) (M.atPt x) D).symm
  rw [← back1 T (h.roll 1) near, e]
  exact strict T (h.roll 1) model bd (hq.roll h) sq hn hc op

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications.Meed
