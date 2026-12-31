module

public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
import OAI.NumberTheory.Langlands.Reservoir.ReservoirCost

/-! Pure on full tips + coarse bounds ⇒ phase-preserving. -/

public section

namespace OAI.NumberTheory.Langlands.Reservoir

open DG _root_.CategoryTheory

variable {J : Type} {U : UFrame J} {P : J → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]

lemma sends_of_pure {Y : TriCat.{0}} {Q : Price Y} {F : (Eff U P w).triCat ⥤ Y}
    (e : TriCat.Exact F) {a b : ℝ}
    (coarse : ∀ M, Q.Icc a b (F.obj ((Db.up (basin U P w)).obj M)))
    (pure : ∀ X, Q.Icc 0 0 (F.obj (full U P w X))) :
    (effPrice U P w).Sends Q F 0 := by
  have s M : Q.Icc 0 0 (F.obj ((Db.up (basin U P w)).obj M)) := by
    exact ⟨up_ge e ⟨a, fun _ => (coarse _).1⟩ (fun _ => (pure _).1) M,
      up_low e ⟨b, fun _ => (coarse _).2⟩ (fun _ => (pure _).2) M⟩
  constructor
  · intro p v h
    rw [sub_zero]
    exact fun _ l => (Db.high_low e s _ v).1 (h l)
  · intro p v h
    rw [add_zero]
    exact (Db.high_low e s _ v).2 h
