/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Game.Vote
public import OAI.NumberTheory.RankCircuits.Flags.Move

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

open Pas Prism Assembly ScaleSeq
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

/-- Stage at one slot (or sector). Y and outputs in ε units;
P in unit scale; phase parameters (including packed) absolute.
No side conditions in syntax. -/
structure Stage (V : C.Obj) where
  board : Board lane V
  y : V.Flag
  turn : Paint lane → V.Aut
  P : V.Flag
  legalTurn : Legal turn

namespace Stage

abbrev instLaw :=
  Law.pull (fun s : Stage V => (s.board,s.y,s.turn,s.P))
attribute [instance] instLaw

instance : AllLegal (Stage V) :=
  ⟨fun s I => ⟨legal_all s.board I, legal_all s.y I, s.legalTurn I, legal_all s.P I⟩⟩

@[legal] theorem legal_mk : Legal (@mk G _ C) := by
  legal_intro I V hV b hb y hy u hu p hp h hh
  exact ⟨hb,hy,hu,hp⟩

@[legal] theorem legal_board : Legal (@board G _ C) := by
  legal_intro I V hV s hs
  exact hs.1

@[legal] theorem legal_y : Legal (@y G _ C) := by
  legal_intro I V hV s hs
  exact hs.2.1

@[legal] theorem legal_turn : Legal (@turn G _ C) := by
  legal_intro I V hV s hs
  exact hs.2.2.1

@[legal] theorem legal_P : Legal (@P G _ C) := by
  legal_intro I V hV s hs
  exact hs.2.2.2



abbrev Reindex : NSA.Obj := lane ⟶ᵢ lane

variable (s : Stage V) (d : Recipe) (q : Strip) (j : ℕ) (ε : ℝˢ)

def run (w : Paint lane) : V.Flag := s.turn w • s.y

def spin (r : Reindex) : V.Flag :=
  Prism.spinVote d q ε s.board r s.y s.run

def vote (r : Reindex) : V.Flag :=
  Prism.vote d q j ε s.board r s.y s.run s.P

lemma vote_eq (r) : s.vote d q j ε r = s.spin d q ε r + s.P.scale (std (rampAmt d q j)) := rfl

@[legal] theorem legal_run : Legal (@run G _ C) := by unfold run; legal

@[legal] theorem legal_spin :
    Legal (fun V (s : Stage (V : C.Obj)) => s.spin d q) := by unfold spin; legal

@[legal] theorem legal_vote :
    Legal (fun V (s : Stage (V : C.Obj)) => s.vote d q j) := by unfold vote; legal

end Stage
end OAI.NumberTheory.RankCircuits.Collision
