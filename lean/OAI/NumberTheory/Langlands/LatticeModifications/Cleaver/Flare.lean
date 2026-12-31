module
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Luster
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Glint

/-! # MX eye germs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Filter PIT

variable {I : Type} {M : Machine I} {p q : Batch M.N}

def Flare (U : UFrame I) (v : Viewer M) (f g : MX M p q) : Prop :=
  ∀ᶠ i in U.f, ∀ k, (v.lamp i).eye.Sheen (f.val i k) (g.val i k)

variable {U : UFrame I} {v : Viewer M} {f g : MX M p q}

lemma Flare.wl (h : Flare U v f g) (w) :
    Flare U v (f.wl w) (g.wl w) :=
  h.mono fun _ s k => (s k).wl _

lemma Flare.wr (h : Flare U v f g) (w) :
    Flare U v (f.wr w) (g.wr w) :=
  h.mono fun _ s k => (s k).wr _

lemma Flare.seq {r} {x y : MX M q r}
    (h : Flare U v f g) (k : Flare U v x y) :
    Flare U v (f.seq x) (g.seq y) :=
  (h.and k).mono fun _ s l => (s.1 l).seq (s.2 l)

lemma Glint.flare {a b} {x y : Shoot M a b}
    (h : Glint U v x y) : Flare U v x.mx y.mx :=
  h.mono fun _ s _ _ _ => s

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
