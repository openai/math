module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Glint

/-! Passing glints to stage limits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Rees
variable {V : Type} {E : V → V → Type} {C D : Ac.{0}}

variable [Abel C] [Measured C] [Serre.Available.{0}] {I : Type}

namespace Glimmer

variable (U : UFrame I)

omit [Serre.Available] in
lemma diamond_seq {O X Y Z : (stagePlan U C).Seq}
    {a : Mor O X} {b : Mor O Y} {c : Mor X Z} {d : Mor Y Z}
    (h : ∀ i, let e := (stagePlan U C).eval i
      Diamond (e.map a) (e.map b) (e.map c) (e.map d)) :
    Diamond a b c d :=
  ((stagePlan U C).seq_short_iff _ _).mpr fun i => (Diamond.map_iff _).mp (h i)

variable {O X Y Z : I → Track E C}
variable (hx : Track.Fits U X) (ho : Track.Fits U O)
  (hy : Track.Fits U Y) (hz : Track.Fits U Z)

def horn_seq (f : ∀ i, (X i).Hom (Y i)) :
    (Track.seq U X hx).Hom (Track.seq U Y hy) where
  app v := (stagePlan U C).seqMor _ _ (fun i => (f i).app v)
  natural e := by
    refine (stagePlan U C).seqMor_ext fun i => ?_
    simp [Track.seq, Track.Hom.natural]

def horn (f : ∀ i, (X i).Hom (Y i)) :
    (Track.limit U X hx).Hom (Track.limit U Y hy) where
  app v := (stagePlan U C).q.map ((horn_seq U hx hy f).app v)
  natural e := by
    dsimp only [Track.limit,Track.post]
    erw [← AF.map_seq, ← AF.map_seq, (horn_seq U hx hy f).natural]

lemma limit (h : ∀ i, Glint (X i) (O i) (Y i) (Z i)) :
    Glint (Track.limit U X hx) (Track.limit U O ho) (Track.limit U Y hy)
      (Track.limit U Z hz) := by
  choose a b c d k using h
  refine ⟨horn U ho hx a, horn U ho hy b, horn U hx hz c, horn U hy hz d, fun v => ?_⟩
  dsimp only [Track.limit, horn, Track.post]
  refine Diamond.map ?_ (stagePlan U C).q_exact
  exact diamond_seq U fun i => k i v

def switch (e : ∀ i, (X i).Iso (Y i)) :
    (Track.limit U X hx).Iso (Track.limit U Y hy) := by
  refine TrackIsoOf (horn U hx hy fun i => (e i).hom) (fun v => ?_)
  dsimp only [Track.limit,horn,Track.post]
  apply AF.map_isIso
  erw [Mor.isIso_iff,ULPlan.seq_monic_iff,ULPlan.seq_epic_iff]
  exact ⟨fun i => ((e i).app v).hom_monic,fun i => ((e i).app v).hom_epic⟩

end Glimmer
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
