module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Whistle.Mouth
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.LoftKick
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Knock

/-! # Knocks from clear switching -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable (a : Dial x U F m d s) (r : Stamp (x.machine m))
variable {p : x.Buttons} {t : ℕ → ℕ}

namespace Whistle

abbrev center := off x U F m a (bill x U F m).stamp

variable {a r} {v : (net x U F m).Obj} {q : Line ℚ d}

theorem dot (i : ready x U F m r v) (h : (center a).live v q) :
    Punch.Dot.Live (X := drill a r) ⟨⟨v,i⟩,q⟩ :=
  (Punch.Dot.live_iff _ (bill x U F m).stamp).mp h

variable {k : Whistle x U F m r} (w : k.Blow a)

namespace Blow


section
variable {G : Graph} {T C : Type} [SmallCategory T] [SmallCategory C]
variable {X Y : Roll G T C} (p : G.Obj → Prop)

abbrev window : Graph := ⟨{v // p v}, fun v w => G.edge v.val w.val⟩

abbrev subset : (window p).Map G := ⟨Subtype.val,fun e => e⟩

def restrict (m : (X.pre (subset p)).Match (Y.pre (subset p)))
    (l : ∀ v, p v → ∀ t, X.live v t → Y.live v t) : Reel X Y where
  ok := p
  live i := l _ i _
  iso {v t} i h := m.iso ⟨v,i⟩ t (l v i t h)
  map {v _ _} f i h k := m.test ⟨v,i⟩ f (l v i _ h) (l v i _ k)
  stroke {v w} e t i j h k :=
    m.edge (show (window p).edge ⟨v,i⟩ ⟨w,j⟩ from e) t (l v i t h) (l w j t k)
end

def reel : Reel (center a) (off x U F m a r) :=
  restrict (ready x U F m r) w.matchRoll fun v i q h =>
    (Punch.Dot.live_iff (X := drill a r) ⟨⟨v,i⟩,q⟩ r).mpr (dot i h)

variable {H : Heart} {f : AF (bill x U F m).reader.heart.C H.C}

abbrev knock (p : f.Scales 1) : Knock x U F m a r H f :=
  Knock.localReel w.reel p

variable (p : f.Scales 1) (i : ready x U F m r v)
variable (z : σ → ℚ) (h : (center a).live v (bundle d z))

lemma fee :
    kick U (x.lamp m) (kiteRoad k) v.val.box (a.tick z).val.box = (w.reel.iso i h).hom ∧
    kick U (x.lamp m) (kiteRoad k).symm v.val.box (a.tick z).val.box = (w.reel.iso i h).inv :=
  loft_kick w (dot i h)

lemma blit :
    ((w.knock p).reel.iso i h).hom = (w.knock p).pole.blit k v.val z :=
  congrArg f.map (w.fee i z h).1.symm

lemma echo :
    ((w.knock p).reel.iso i h).inv = (w.knock p).pole.echo k v.val z :=
  congrArg f.map (w.fee i z h).2.symm

end Blow
end Whistle

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
