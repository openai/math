module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Square

/-!
# Walking repeatedly
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}

/-- Stop in another frame; payload pulled literally. -/
abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Theme.Pad.piece (i : S.Pad U) (f : J → I) (t : Tempo V) :
    (S.pull f).Pad V :=
  ⟨i.pal,t,i.name,i.data.pull f⟩

namespace Years

structure Reunion (x : Years K S) (f : V.Reindex U) (β : TempoBand U) (γ : TempoBand V)
    (p : x.Buttons) (s : ℕ → ℕ) (A : S.Patch) (C : (S.pull f).Patch) (g F : Face) : Prop where
  left : x.Ground β p s A g F
  right : (x.pull f).Ground γ (p.pull f) s C g F
  opens : (A.pull f).Opens C γ F

namespace Reunion

variable {f : V.Reindex U} {A : S.Patch} {C : (S.pull f).Patch} {g F : Face}
  {i j : S.Pad U} {t t' : Tempo V}
variable (h : x.Reunion f β γ p s A C g F)
include h

omit [Serre.Available] in
lemma piece (hi : A.Fits β g F i) (sy : i.tempo.Sync f t) (band : γ.time t) :
    C.Fits γ g F (i.piece f t) := by
  have cs : i.card.Sync f (i.piece f t).card := ⟨sy,rfl,rfl⟩
  have ok := (Theme.Patch.ok_reindex f (Deck.sync_singleton cs)).mp hi.works
  have hk : (A.pull f).Fits γ g F (i.piece f t) := Theme.Patch.fits hi.pal band ok
  have over : γ.Over {(i.piece f t).card} F := by
    refine ⟨⟨hk.valid, Finset.singleton_nonempty _, ?_, ?_⟩, hk.time⟩
    · simp only [Finset.mem_singleton, forall_eq]
      exact h.left.ne.mono hi.pal.1
    · simp only [Finset.mem_singleton, forall_eq]
      exact hi.pal.2
  exact Theme.Patch.fits hi.pal band (h.opens over ok)

private lemma revival (D : Depot K) :
    D.Revival x f β γ p s (A.sector U g F) (C.sector V g F) Eq (fun _ => g) where
  left := h.left.proud D
  right := h.right.proud D
  connected := sector_connected A C h.left.sub _ rfl
  opens u _ v := h.opens (v.mono u.right.2)

omit [Serre.Available] in
private lemma span (hi : A.Fits β g F i) (sy : i.tempo.Sync f t) (band : γ.time t) :
    (Theme.replay f β γ (A.sector U g F) (C.sector V g F) Eq).Span i (i.piece f t) :=
  ⟨hi,h.piece hi sy band,rfl,⟨sy,rfl,rfl⟩,rfl⟩

lemma walk [Theme.GrowLaw] (l : D.Law)
    (hi : A.Fits β g F i) (si : i.tempo.Sync f t) (ti : γ.time t)
    (hj : A.Fits β g F j) (sj : j.tempo.Sync f t') (tj : γ.time t')
    (a : i.tempo ≤ j.tempo) (a' : t ≤ t') :
    CommSq (D.walk x A g F i j) (D.echo x f g i.data) (D.echo x f g j.data)
      (D.walk (x.pull f) C g F (i.piece f t) (j.piece f t')) := by
  have u := h.span hi si ti
  have v := h.span hj sj tj
  rw [(h.left.tracks l.toBasicLaw).eq hi hj a, (h.right.tracks l.toBasicLaw).eq u.right v.right a']
  exact ((h.revival D).valid l.toBasicLaw l.toEchoLaw).square u v a a'

end Reunion
end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
