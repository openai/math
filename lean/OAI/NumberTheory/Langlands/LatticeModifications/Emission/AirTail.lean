module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Tailwind

/-!
# Raw air service
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

lemma Calendar.Match.tailwind {c : Calendar x b y} (h : c.Match m n) (st : c.Stable)
    (F : Face) : (c.projector F m n).Tailwind where
  face := rfl
  kit := h.tray.mono fun _ e =>
    show _ from (congrArg (fun t : Tray => t.kit.tokens) e.symm).subset
  roles := b.eventually_iff.mpr (st.changes.mono fun i v =>
    (v.seed.and (b.back i)).mono fun j p =>
      show (x (b.base j)).rolesSeed ⊆ _ from p.2.symm ▸ p.1)
  guard := rfl
  issues := (h.accepts.and st.authority).mono fun _ v => ⟨v.1,v.2 _ _ _⟩

namespace Years.Grown

lemma even (h : x.Grown U p s F m) : (x.lot U F m).Even :=
  fun i => (h.choose_spec.lamp i).scale

end Years.Grown

namespace Shift.Air

variable (h : k.Air p q s F m n r)
include h

lemma matches_calendar : k.calendar.Match m n :=
  h.ignited.stable.accepts h.links h.src.choose_spec.sound h.tgt.choose_spec.sound

lemma tailwind : (k.projector F m n).Tailwind :=
  h.matches_calendar.tailwind h.ignited.stable.calendar F

lemma plugged : (k.projector F m n).Plugged :=
  Projector.plugged_of_even _ h.tailwind.whole h.src.even h.tgt.even

end Shift.Air
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
