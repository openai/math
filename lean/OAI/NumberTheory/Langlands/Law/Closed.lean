module

public import OAI.NumberTheory.Langlands.Law.Realizable

/-!
# Closure and restriction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {A B C D : Ac.{0}}

def Check.map (H : AF C D) : Check C A → Check D A
  | .tail X => .tail (H X)
  | .head X => .head (H X)
  | .identity X => .identity (H X)
  | .add f g => .add (H.map f) (H.map g)
  | .comp f g => .comp (H.map f) (H.map g)
  | .test t => .test (t.map H (AF.id A))

theorem BiChart.eval_map [Abel B] [Tensor B] [Measured B] (P : BiChart D B)
    (H : AF C D) (j : AF A B) (q : Check C A) :
    P.eval j (q.map H) = (P.pull H).eval j q := by
  cases q with
  | tail | head | test => rfl
  | identity | add | comp =>
    simp only [Check.map, eval, pull, H.map_aid, H.map_add, H.map_seq] <;> rfl

variable [Tensor A]

theorem TLaw.target_map (L : TLaw D A) (H : AF C D) (q : Check C A) :
    L.target (q.map H) = (L.pull H).target q := by
  cases q with
  | test | add => rfl
  | tail | head | identity | comp => exact (L.pull_mass H _).symm

theorem continuous_target : Continuous (TLaw.target (A := A) (C := C)) := by
  refine continuous_pi fun q => ?_
  cases q <;> dsimp only [TLaw.target, TLaw.mass, TLaw.rk]
  all_goals first | exact continuous_apply _ | exact continuous_const

theorem isClosed_isBalanced (S : ActionA C A) :
    IsClosed {L : TLaw C A | IsBalanced S L} := by
  have : Continuous (fun L : TLaw C A => internal S L.rk) :=
    continuous_pi fun _ => continuous_apply _
  simp only [isBalanced_iff]
  exact isClosed_eq continuous_id this

variable [Abel A] [Measured A]

theorem isClosed_realizable : IsClosed {L : TLaw C A | Realizable L} :=
  isClosed_closure.preimage continuous_target

theorem isClosed_compatible (S : ActionA C A) :
    IsClosed {L : TLaw C A | Compatible S L} := by
  have h := isClosed_realizable.inter (isClosed_isBalanced S)
  refine Eq.mp (congrArg IsClosed ?_) h
  ext
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.realizable,h.balanced⟩⟩

theorem Realizable.pull {L : TLaw D A} (h : Realizable L) (H : AF C D) :
    Realizable (L.pull H) := by
  let p : (Check D A → ℝ) → (Check C A → ℝ) := fun f q => f (q.map H)
  have hp : Continuous p := continuous_pi fun _ => continuous_apply _
  unfold Realizable
  rw [← show p L.target = (L.pull H).target from funext (L.target_map H)]
  refine closure_minimal ?_ (isClosed_closure.preimage hp) h
  rintro _ ⟨P,rfl⟩
  exact subset_closure ⟨P.pull H, (funext (P.eval_map H _)).symm⟩

end OAI.NumberTheory.Langlands.Law
