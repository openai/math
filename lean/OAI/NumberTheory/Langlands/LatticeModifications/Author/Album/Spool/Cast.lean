module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Lanes

/-!
# Unfolded prices on today's poses

Scene casting and Day authority through the unfolded frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory DG
open Wall Wall.Ordnance
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

variable [Serre.Available.{0}]
    (r : Spool x U V)

abbrev stage := r.years.stage (V.bindConst U)

abbrev priceCast (f : Face) (a : b.Snap) (g : Face) (a' : b.Snap) (c : Seal.Mode) :=
  r.stage.cast c f (r.records a) g (r.records a')

abbrev enter (f : Face) (a : b.Snap) (g : Face) (a' : b.Snap) (c : Seal.Mode) :=
  r.stage.next c f (r.records a) g (r.records a')

abbrev saleAt (f : Face) (a : b.Snap) (g : Face) (a' : b.Snap) (c : Seal.Mode) :=
  r.stage.Sale c f (r.records a) g (r.records a')

variable {f g : Face} {k : ℝ}

omit [Serre.Available] in
lemma play_aug (u : Theme.Records.Augment U f a.m g a'.m k) :
    Theme.Records.Augment (V.bindConst U) f (r.records a) g (r.records a') k := by
  refine ⟨u.face,u.slots,V.eventually_bind.mpr (.of_forall fun _ => u.enlarges), u.pos, ?_⟩
  intro m hm
  refine tendsto_def.mpr fun S hS => V.eventually_bind.mpr ((V.eventually_bind.mp hm).mono ?_)
  intro j hj
  exact u.rate (fun i => m ⟨j,i⟩) hj hS

namespace Turning

open CategoryTheory.Langlands

variable {r} [LocalCore C] [SemTensor C] [TailTensor C]
    (h : r.Turning border)
include h

omit [Serre.Available] in
theorem lane (l : a.Lane f) :
    r.years.Age (V.bindConst U) r.buttons r.grade (a.d.right V) f (r.records a) :=
  let ⟨_, w, _⟩ := l.focus
  h.age w l.covers l.nonempty

variable [DayLaw]

theorem sale (l : a.Lane f) (l' : a'.Lane g)
    (u : Theme.Records.Augment U f a.m g a'.m k) (c : Seal.Mode) :
    r.saleAt f a g a' c k :=
  (h.lane l).sale c (h.lane l') (r.play_aug u)

theorem iso (p : Snap.Pass g a a' k) (c : Seal.Mode) :
    IsIso (r.enter g a g a' c) := by
  refine (h.lane p.source).incl_iso c (h.lane p.target) (r.play_aug p.rate)
    (Deck.play_mono _ p.deck) ?_
  obtain ⟨i,u,t⟩ := p.cofinal
  refine ⟨i.right V,(Deck.mem_play _).mpr ⟨_,u,rfl⟩,?_⟩
  intro j y
  obtain ⟨j,y₁,rfl⟩ := (Deck.mem_play _).mp y
  exact Tempo.right_mono _ (t j y₁)

end Turning
end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
