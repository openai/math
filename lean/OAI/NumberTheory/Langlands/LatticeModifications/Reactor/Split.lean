module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Parity
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
public import OAI.NumberTheory.Langlands.LatticeModifications.Daisle
public import OAI.NumberTheory.Langlands.LatticeModifications.Perigone.Lock
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskEntry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

set_option autoImplicit false
open Legation Dusk Twilight Supply ArithmeticIntersections.Arith FundamentalCurve

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]

def Fixed (M : T.Lock) : Prop :=
  ∀ k ∈ M.H, ∀ (e : S.Emb) (x : F),
    GalCompact.artin T.K S.split k (e x) = e x

abbrev large (M : T.Lock) := Perigone.joint M (gal W T)
abbrev orbit (M : T.Lock) := Perigone.galaxy M _ (gal_open W T)

abbrev row (a : Watch W T) (M : T.Lock) (d : Entry W T)
    (s : Style S) (x : Col → S.clock.Color) : Legation.Row S (B := W.bg) M.unary :=
  ⟨d.o, d.l, _, (a.sheet d.donor).still.comp M.unarySub.incl, s.near d.l x⟩

structure Live (a : Watch W T) : Prop where
  fixed (M : T.Lock) (d : Entry W T)
    (s : Style S) (f : Face) (x : Col → S.clock.Color)
    (ready : s.Ready d.l) (short : s.Short d.o.p f x)
    (h : Probe (B := W.bg) (orbit M) (row a (large M) d s x) f) :
    Fixed M
  backs (M : T.Lock) (d : Entry W T)
    (s : Style S) (f : Face) (x : Col → S.clock.Color)
    (ready : s.Ready d.l) (short : s.Short d.o.p f x) :
    (row a M d s x).Backs f
  globe (M : T.Lock) (h : Fixed M) {D : Type} [Nonempty D] (d : D → Entry W T)
    (s : Style S) (f : Face) (x : Col → S.clock.Color)
    (ready : ∀ i, s.Ready (d i).l) (short : ∀ i, s.Short (d i).o.p f x) :
    Globe (fun i => row a M (d i) s x) f

omit [VelocityKit] [T.ProductLaws] in
lemma fixed_large (M : T.Lock) : Fixed (large M) := by
  intro k hk e x
  have hg : k ∈ (gal W T).H := hk.2
  simp only [gal, ← ker_eq] at hg
  have h : GalCompact.artin T.K S.split k = 1 := hg
  rw [h]
  rfl

lemma Live.hydra {a : Watch W T} (on : Live a) (M : T.Lock) (h : Fixed M)
    {D : Type} (d : D → Entry W T)
    (s : Style S) (f : Face) (x : Col → S.clock.Color)
    (ready : ∀ i, s.Ready (d i).l) (short : ∀ i, s.Short (d i).o.p f x) :
    Hydra (fun i => row a M (d i) s x) f := by
  intro I U A z r
  rcases isEmpty_or_nonempty D with _ | _
  · exact ⟨fun _ => ⊤, isEmptyElim⟩
  obtain ⟨q, hon⟩ := on.globe M h d s f x ready short
  obtain ⟨m, hm⟩ := (hon U).1.rich A z r
  exact ⟨m, fun i => (hon U).2 i A z r m hm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
