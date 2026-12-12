module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFrame
public import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCoeff

/-!
# Pairing against packet cohomology

This is a support cup pairing on the fiber. On one side is
cohomology relative to the boundary of the fiber. On the other side
is the packet (cohomology of the total space relative to the fiber).
We use a map from the latter into ordinary cohomology of the open
fiber: restriction followed by inverse boundary.

The pairing is horizontal by topological functoriality and the
choice of an orientation coming from total cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Betti Set Function Topology

abbrev Farm.top (F : Farm) : ℤ := 2*F.r

lemma Farm.up (F : Farm) : (F.r:ℤ) + 1 = F.d := by simp [Farm.d]

lemma Farm.middle (F : Farm) : (F.r:ℤ) + F.r = F.top := (two_mul _).symm

namespace TameFamily

variable {F : Farm} (G : TameFamily F) (R : Type) [Field R]

abbrev center (a : G.good) := G.packet.core a

abbrev Van (a : G.good) := G.packet.E R F.d a

abbrev Inp (a : G.good) := subH R (G.outer a) F.r

abbrev Env := cohom R G.total F.d

abbrev Regular (a : G.good) :=
  SupportPair (subVal (G.outer a)) (subVal (G.center a))

lemma regular {a : G.good} (h : BettiRegular (G.Y a)) (h' : BettiRegular (G.outer a)) :
    G.Regular a :=
  SupportPair.val h h'
    ((G.open_locus F.W).preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    (fun x hx => ⟨⟨x,not_not.mp hx⟩,rfl⟩)

abbrev rootMap (a : G.good) : G.Inp R a →ₗ[R] cohom R (G.Y a) F.r :=
  πH R _ _

abbrev δ (a : G.good) : cohom R (G.Y a) F.r →ₗ[R] G.Van R a :=
  δH R _ F.up

/-- Restrict and scale. -/
def scale (θ : cohom R G.total F.top) (a : G.good) :
    R →ₗ[R] cohom R (G.Y a) F.top :=
  LinearMap.toSpanSingleton R _ (pullH R (subVal _) _ θ)

structure Dial where
  gap : HGap R F.r F.d G.packet.marked
  θ : cohom R G.total F.top
  bij (a) : Bijective (G.scale R θ a)

section
variable {R} {a b : G.good}

lemma route_scale (p : Path a b) (θ : cohom R G.total F.top) (r) :
    pullH R (G.packet.route p) _ (G.scale R θ a r) = G.scale R θ b r := by
  erw [scale,LinearMap.toSpanSingleton_apply,map_smul,G.packet.pullH_route_total]
  rfl

lemma bij_all {θ : cohom R G.total F.top} (h : Bijective (G.scale R θ a))
    (b : G.good) : Bijective (G.scale R θ b) := by
  have := G.connected_good
  let p : Path a b := PathConnectedSpace.somePath a b
  exact (funext (G.route_scale p θ)) ▸
    (G.packet.bijective_pullH_route R F.top p).comp h

namespace Dial

variable {G} (d : G.Dial R)

abbrev scale (a : G.good) := G.scale R d.θ a

def log (a : G.good) : cohom R (G.Y a) F.top ≃ₗ[R] R :=
  (LinearEquiv.ofBijective _ (d.bij a)).symm

lemma scale_log (x) : d.scale a (d.log a x) = x :=
  (d.log a).symm_apply_apply x

lemma log_route (p : Path a b) (x) :
    d.log b (pullH R (G.packet.route p) _ x) = d.log a x := by
  apply (d.bij b).1
  rw [scale_log, ← G.route_scale p, scale_log]

abbrev enter (a : G.good) : G.Van R a →ₗ[R] cohom R (G.center a) F.r :=
  d.gap.arrival _

def pairTop (a : G.good) :
    G.Inp R a →ₗ[R] G.Van R a →ₗ[R] cohom R (G.Y a) F.top :=
  (((supportCup _ (subVal (G.center a)) F.middle).compr₂ (πH R _ _)).comp (d.enter a)).flip

lemma pairTop_apply (c e) :
    d.pairTop a c e =
      πH R _ _ (supportCup _ (subVal (G.center a)) F.middle (d.enter a e) c) := rfl

def pair (a : G.good) : G.Inp R a →ₗ[R] G.Van R a →ₗ[R] R :=
  (d.pairTop a).compr₂ (d.log a).toLinearMap

lemma pair_def (c e) :
    d.pair a c e = d.log a (d.pairTop a c e) := rfl

variable [SupportProducts]

lemma pair_δ (ha : G.Regular a) (c y) :
    d.pair a c (G.δ R a y) = d.log a (cupH F.middle y (G.rootMap R a c)) := by
  rw [pair_def,pairTop_apply,δ,enter,d.gap.arrival_δ,ha.supportCup_pullH,πH_relCupRightH]

lemma pair_route (ha : G.Regular a) (hb : G.Regular b) (p : Path a b) (c e) :
    d.pair b (subPull R _ (route_outer p) _ c) (G.packet.tr R F.d (.mk p) e) =
      d.pair a c e := by
  erw [pair_def,pair_def,← d.log_route p,pairTop_apply,pairTop_apply,
    enter,G.packet.arrival_tr, subPull_def,
    ← hb.relPullH_supportCup F.middle ha _ _ _ _ rfl, πH_relPullH]
  rfl

end Dial

variable (R)

/-- Writer. -/
abbrev send (a : G.good) : G.Inp R a →ₗ[R] G.Van R a :=
  G.δ R a ∘ₗ G.rootMap R a

lemma send_route (p : Path a b) (c) :
    G.send R b (subPull R _ (route_outer p) _ c) =
      G.packet.tr R F.d (.mk p) (G.send R a c) := by
  simp only [send, LinearMap.comp_apply, δ, rootMap, subPull_def]
  erw [πH_relPullH, G.packet.tr_δ]

abbrev save (a : G.good) : G.Van R a →ₗ[R] G.Env R :=
  πH R _ _

end

/-! ### Coefficients -/

variable (L : Type) [Field L] [Algebra R L] (a : G.good)

abbrev castVan : G.Van R a →ₗ[R] G.Van L a := relExtendH R L _ _
abbrev castInp : G.Inp R a →ₗ[R] G.Inp L a := relExtendH R L _ _
abbrev castEnv : G.Env R →ₗ[R] G.Env L := extendH R L _ _

lemma save_cast (e) :
    G.save L a (G.castVan R L a e) = G.castEnv R L (G.save R a e) :=
  (postH_πH ..).symm

lemma send_cast (c) :
    G.send L a (G.castInp R L a c) = G.castVan R L a (G.send R a c) := by
  simp only [send,LinearMap.comp_apply,δ,rootMap,castInp,castVan,relExtendH_eq,
    relPostH_δH,postH_πH]

lemma scale_cast (θ) (r) :
    G.scale L (extendH R L _ _ θ) a (algebraMap R L r) =
      extendH R L _ _ (G.scale R θ a r) := by
  simp only [scale,LinearMap.toSpanSingleton_apply,map_smul,extendH_pullH,algebraMap_smul]

namespace Dial

variable {G R L a} (d : G.Dial R) (f : G.Dial L)

def Up : Prop :=
  f.θ = extendH R L _ _ d.θ

lemma enter_cast (e) :
    f.enter a (G.castVan R L a e) = extendH R L _ _ (d.enter a e) := by
  apply (f.gap.δ_bijective (HGap.atPiece (G.Y a) _)).1
  erw [enter,f.gap.δ_arrival,extendH_eq,← relPostH_δH,enter,d.gap.δ_arrival,
    HGap.res,HGap.res,relPostH_relPullH]
  rfl

variable {d f}

lemma Up.log (h : d.Up f) (x) :
    f.log a (extendH R L _ _ x) = algebraMap R L (d.log a x) := by
  apply (f.bij a).1
  rw [scale_log,h,scale_cast,scale_log]

lemma Up.pair [SupportProducts] (h : d.Up f) (ha : G.Regular a) (c e) :
    f.pair a (G.castInp R L a c) (G.castVan R L a e) =
      algebraMap R L (d.pair a c e) := by
  rw [pair_def,pair_def,← h.log,pairTop_apply,pairTop_apply,enter_cast d,
    extendH_eq,extendH_eq,postH_πH,ha.relPostH_supportCup]
  rfl

end Dial

/-! ### Middle pairing -/

/-- Ambient nondegeneracy. -/
def Rich : Prop :=
  ∀ y, G.δ R a y = 0 →
    (∀ x, G.δ R a x = 0 → cupH F.middle x y = 0) → y = 0

def Nonsingular : Prop :=
  ∀ y : cohom R (G.Y a) F.r, (∀ x, cupH F.middle x y = 0) → y = 0

namespace Dial

variable [SupportProducts] {G R a} (d : G.Dial R) (ha : G.Regular a)
include d ha

lemma send_zero (rich : G.Rich R a) (c) :
    G.send R a c = 0 ↔ G.rootMap R a c = 0 := by
  constructor
  · intro h
    apply rich _ h
    intro x hx
    apply (d.log a).injective
    rw [← d.pair_δ ha,hx,map_zero,map_zero]
  · intro h
    rw [send,LinearMap.comp_apply,h,map_zero]

lemma detect (rich : G.Rich R a) (nons : G.Nonsingular R a) (c) :
    G.send R a c = 0 ↔ ∀ e, G.save R a e = 0 → d.pair a c e = 0 := by
  rw [d.send_zero ha rich]
  constructor
  · intro h e he
    obtain ⟨x,rfl⟩ := (exact_δH_πH R _ F.up e).mp he
    rw [d.pair_δ ha,h,map_zero,map_zero]
  · intro h
    apply nons
    intro x
    apply (d.log a).injective
    rw [← d.pair_δ ha,h,map_zero]
    exact (exact_δH_πH R _ F.up _).mpr ⟨x,rfl⟩

end Dial

end TameFamily
end OAI.NumberTheory.Transcendence.MumfordTate.M
