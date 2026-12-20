module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Sound
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.IntervalRebate
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Quot
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Pi

/-!
# Weak curve generated from a kit
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}


namespace Kit
variable (K : Kit wt) [K.Law] {F G : K.Face}

@[implicit_reducible]
def build : WC wt where
  pos := K.pos
  C := K.C
  H := K.H
  motion := K.motion
  unit := K.unit
  cFull := K.cFull
  cBounded := K.cBounded
  hFull := K.hFull
  hBounded := K.hBounded
  Label := K.Chart
  d := Chart.d
  prodLabel a b := Chart.prod a b
  piLabel a := Chart.pi a
  subLabel := Chart.sub
  quotLabel := Chart.quot

def anchor : K.build.Anchor := ⟨Chart.Arrow⟩

instance anchorLaw : K.anchor.Law where
  core := {
    has := K.has_chart
    rank_red a v x := Chart.rank_red a v x
    red_top A := Chart.red_top (K := K) A
    red_bot A := Chart.red_bot (K := K) A
    d_bot := Chart.d_bot
    good_top := Chart.good_top
    bdd a := Chart.bdd a
    usc a := Chart.usc a
    id a := Chart.Arrow.id a
    zero a b := Chart.Arrow.zero a b
    comp h k := Chart.Arrow.comp h k
    add h k := Chart.Arrow.add h k
    neg h := Chart.Arrow.neg h
    fst a b := Chart.fst a b
    snd a b := Chart.snd a b
    inl a b := Chart.inl a b
    inr a b := Chart.inr a b
    sends h := Chart.Arrow.sends (K := K) h
    carries h := Chart.Arrow.carries (K := K) h
    rebate h := Chart.Arrow.rebate h
  }
  d_sub := Chart.d_sub
  d_quot := Chart.d_quot
  incl a x h := Chart.arrow_incl a x h
  proj a x h := Chart.arrow_proj a x h
  eval a := Chart.eval a
  single a i := Chart.single a i
  transport a := Chart.transport a

instance sound : K.build.Sound := K.anchor.sound

@[implicit_reducible]
def coat (a : K.Label F) : K.build.Coat F :=
  ⟨F.base,Eventually.of_forall fun _ => rfl,K.initial a⟩

abbrev bundle (a : K.Label F) := (K.coat a).bundle

theorem deg_bundle (a : K.Label F) (X) : (K.bundle a).deg X = K.d a X := by
  change (K.initial a).d X + ↑(∑ᶠ v, wt v * (F.red v X).idx (F.base v) (F.base v)) = _
  simp [d_initial,Tower.Sub.idx_self]

variable {K} {a : K.Label F} {b : K.Label G}
variable {f : F.obj ⟶ₒ G.obj} {g : ∀ v, F.loc v ⟶ₜ G.loc v}

theorem Arrow.wire (h : K.Arrow a b f g) : K.anchor.Wire (K.bundle a) (K.bundle b) f g :=
  ⟨h.initial,h.sends⟩

theorem Arrow.integral (h : K.Arrow a b f g) : (K.bundle a).Integral (K.bundle b) f :=
  h.wire.integral

theorem Arrow.spec (h : K.Arrow a b f g) (v) : (K.bundle a).Spec (K.bundle b) f v (g v) :=
  h.wire.spec v

variable (K a b)

private theorem pre_prod_initial (X) :
    ((K.initial a).prod (K.initial b)).label.pre X = X := by
  let A := ((K.initial a).prod (K.initial b)).label
  change A.pre X = X
  ext x
  obtain ⟨y,rfl⟩ := A.surj x
  exact A.mem_pre X y

theorem deg_prod_bundle (X) :
    ((K.bundle a).prod (K.bundle b)).deg X = K.d (K.prod a b).label X := by
  let z := (K.initial a).prod (K.initial b)
  change z.label.d X + ↑(∑ᶠ v, wt v * (z.red v X).idx
      ((F.base v).prod (G.base v)) ((F.base v).prod (G.base v))) = _
  simp only [Tower.Sub.idx_self, mul_zero, finsum_zero, WithBot.coe_zero, add_zero]
  have h := z.label.d_add X
  rw [pre_prod_initial,pre_prod_initial,Law.d_bot,add_zero] at h
  exact h

theorem red_prod_bundle (v X) :
    ((K.bundle a).prod (K.bundle b)).red v X = (K.prod a b).red v X := by
  let A := ((K.initial a).prod (K.initial b)).label
  apply Tower.Sub.ext
  intro x
  obtain ⟨y,rfl⟩ := (A.onto v).surjective x
  have h := A.match_red v X y
  rw [pre_prod_initial] at h
  exact h

end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
