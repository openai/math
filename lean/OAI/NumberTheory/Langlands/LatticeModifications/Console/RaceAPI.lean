module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Trials
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.League

/-!
# Clearing dichotomy
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Console

open Supply Shuttle.Matches

theorem Staked.pays {I : Type} {U : UFrame I} {G : Type} [AddCommGroup G]
    {B : I → Bench} {W : I → Heart} {R : ∀ i, Graded (B i).N G}
    {e : ∀ i, (B i).Eye (W i)} {S : ∀ i, Screen (R i) (e i)}
    {y : ∀ i, Pkt (B i).N G} (h : Staked U S y) :
    Paid U (A := fun i => (S i).H) (B := W) (fun i => (S i).E (y i)) :=
  h.paid.imp fun _ b => b.mono fun i t => ⟨(S i).exact _, t⟩

class RaceLaw : Prop where
  race : ∀ {I : Type} {U : UFrame I}
    {B : I → Bench} {W : I → Heart} {R : ∀ i, Graded (B i).N Grade}
    {e : ∀ i, (B i).Eye (W i)} {S : ∀ i, Screen (R i) (e i)}
    {F : Face} {K : I → Kit} {s : I → Scale}
    {m : I → Marker} {z : I → Grade} {σ : ∀ i, (B i).N}
    {stock tips : (∀ i, (S i).H.C) → Prop},
    Racetrack U S F K s m z σ stock tips →
    League U (A := fun i => (S i).H) (B := W)
      (fun i => (S i).E (.atom (z i) (σ i))) stock tips

theorem Racetrack.league [RaceLaw] : ∀ {I : Type} {U : UFrame I}
    {B : I → Bench} {W : I → Heart} {R : ∀ i, Graded (B i).N Grade}
    {e : ∀ i, (B i).Eye (W i)} {S : ∀ i, Screen (R i) (e i)}
    {F : Face} {K : I → Kit} {s : I → Scale}
    {m : I → Marker} {z : I → Grade} {σ : ∀ i, (B i).N}
    {stock tips : (∀ i, (S i).H.C) → Prop},
    Racetrack U S F K s m z σ stock tips →
    League U (A := fun i => (S i).H) (B := W)
      (fun i => (S i).E (.atom (z i) (σ i))) stock tips :=
  RaceLaw.race

end OAI.NumberTheory.Langlands.LatticeModifications.Console

