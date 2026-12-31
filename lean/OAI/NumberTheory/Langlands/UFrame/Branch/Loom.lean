module

public import OAI.NumberTheory.Langlands.UFrame.Branch.Far

/-!
# Loom for salary appointment calendars
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame.Branch

open Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  (b : U.Branch V)

/- Replay an appointment `b` after drawing a second copy of
the rank calendar. Slow calendar determines appointment.
Viewed over a fixed slow year, this becomes a valid appointment
over the fast calendar as well. -/

abbrev loomRow (i : I) := U.bind (fun _ => b.over i)

abbrev weft (i : I) : U.Branch (b.loomRow i) := .left _ _

abbrev loom := U.bind b.loomRow

@[implicit_reducible] def warp : (U.bind (fun _ => U)).Branch b.loom where
  base t := ⟨t.1,t.2.1⟩
  over k := ⟨(b.over k.1).ultra.map fun j => ⟨k.1,k.2,j⟩⟩
  back k := show ∀ᶠ _ in (b.over k.1).f, k=k from .of_forall fun _ => rfl
  eventually_iff := .rfl

lemma shuttle (i : I) : b.warp.Bridges (b.weft i) (fun x => ⟨i,x⟩) (fun x => ⟨i,x⟩) :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

open Classical in
/-- To project to the original appointment,
rectify the width index on null sets so the square commutes literally. -/
def rectify (i : I) (j : J) : J :=
  if b.base j = i then j else (b.back i).exists.choose

lemma exact_base (i : I) (j : J) : b.base (b.rectify i j) = i := by
  unfold rectify
  split
  · assumption
  exact (b.back i).exists.choose_spec

lemma rectify_tendsto (i : I) :
    Tendsto (b.rectify i) (b.over i).f (b.over i).f :=
  tendsto_id.congr' ((b.back i).mono fun _ h => (ite_eq_left h).symm)

lemma unweave : b.Bridges b.warp Sigma.fst (fun t => b.rectify t.1 t.2.2) :=
  ⟨fun _ => b.exact_base _ _, fun k _ h => b.rectify_tendsto k.1 h⟩

def warpBase : b.loom.Reindex V :=
  ⟨_, b.unweave.tendsto (left _ _).tendsto⟩

variable {b} {w : J → ℝ}

lemma Far.replay (f : b.Far w) : b.warp.Far (w ∘ b.warpBase) :=
  f.bridge b.unweave (left _ _).tendsto

lemma Far.viewReplay (f : b.Far w) :
    ∀ᶠ i in U.f, (b.weft i).Far (w ∘ b.warpBase ∘ fun x => ⟨i,x⟩) :=
  f.mono fun i h => .of_forall fun _ _ v => (h.comp (b.rectify_tendsto i)) v

end OAI.NumberTheory.Langlands.UFrame.Branch
