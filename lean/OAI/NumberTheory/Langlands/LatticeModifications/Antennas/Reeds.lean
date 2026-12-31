module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.PipeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Whistle.Huff
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Baton

/-! # Lens beats are backed -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable (a : Dial x U F m d s) (r : Stamp (x.machine m))
variable {p : x.Buttons} {t : ℕ → ℕ}

namespace Whistle

variable {a r}

structure Wind (k : Whistle x U F m r) (a : Dial x U F m d s) : Prop where
  ready : ∀ v, ready x U F m r v
  blow : k.Blow a

theorem wind [Bare.Hand] (a : Dial x U F m d s) (k : Whistle x U F m r)
    (g : x.Grown U p t F m) (h : x.AtMark U m F 1 r) (hk : k.ok) :
    k.Wind a :=
  let q := h.placed g.choose_spec a.calibrated.accepts
  ⟨fun v => q.seed (v,0),k.blow g.choose_spec hk (seated _ _ q)⟩

end Whistle
end

namespace LensLeg

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
    {π : U.Branch V} {P : Projector (x.lot U F m) (y.lot V F n) π}
    {α : house x U F m ⟶ house y V F n}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable (g : LensLeg P α) (l : LensDial P d s) {u : P.Band} (z : l.Match u)
variable (k : Whistle x U F m l.left) (k' : Whistle y V F n l.right)
variable {k k'} (w : k.Wind l.src) (w' : k'.Wind l.tgt)

abbrev hit : g.LeftKnock l := w.blow.knock g.left_ok
abbrev hit' : g.RightKnock l := w'.blow.knock g.right_ok

abbrev duo : g.wing.signal.Yoke ((g.pole l).log.pre g.wing.left) (g.echo l).log :=
  ((g.hit l w).reel.pre _).yoke (g.hit' l w').reel
    (fun _ => w.ready _) (fun _ => w'.ready _) (g.yoke l z)

lemma chord {v : g.wing.core.Obj} {i}
    (h : g.Matches l z k k' v i) :
    ∀ᶠ t in atTop, ∀ h k,
      Germs.rep i.hom t = ((g.duo l z w w').iso v (bundle d t) h k).hom := by
  refine h.mono fun t e a b => ?_
  have m := w.ready (g.wing.left.obj v)
  have n := w'.ready (g.wing.right v)
  have ok := g.ok l v (bundle d t) ((g.hit l w).reel.live m a)
  let fee := ((g.midway l z v t).total ok).hom
  exact (e ok).trans <| congrArg₂ (fun f r => f ≫ₐ fee ≫ₐ r)
    (w.blow.blit g.left_ok m t a).symm
    (w'.blow.echo g.right_ok n t b).symm

lemma backed : Backed (g.duo l z w w') (g.beat l z k k') := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ i h
  cases h with
  | hear v _ h => exact Licensed.ok (z := g.duo l z w w') v _ (g.chord l z w w' h)

variable [MintLaw] [PricingAPI] [ScannerLaw] [PrismLaw] [Bare.Hand]

theorem music {p q t} {c : Carriers α}
    (xg : x.Grown U p t F m) (yg : y.Grown V q t F n)
    (e : Sunny s) (hk : k.ok) (hk' : k'.ok) (hc : g.Allows c)
    (a : Powered x U F m) (b : Powered y V F n) (j : LengthComplete g.common.C) :
    Music α c (g.beat l z k k') := by
  have v := k.wind l.src xg l.mark₁ hk
  have v' := k'.wind l.tgt yg l.mark₂ hk'
  obtain ⟨i,hi⟩ := hc
  exact Antennas.music e a b g.left_ok g.right_ok g.reach j
    g.crosses.fixture.resolves g.wing.full (g.duo l z v v') i.carry hi (g.backed l z v v')

end LensLeg

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
