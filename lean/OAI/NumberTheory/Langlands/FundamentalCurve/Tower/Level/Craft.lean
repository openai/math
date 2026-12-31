module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Jaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Sandwich
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Scores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill

/-!
# Displaying normalized binary fields from spools
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}

@[expose] public section

/-- Local hypotheses for sections on the mixed pose grid. -/
class BenchKit (L : T.Level) : Prop where
  core : L.CoreScores
  denom : L.denoms.Laws
  lam : L.ground.LambdaRules
  top : L.arena.Top
  pack : L.wires.AmpPack
  syl : L.wires.Sylvester

namespace BenchKit
attribute [scoped instance] core denom lam top pack syl
end BenchKit

namespace Spool

open scoped BenchKit

variable {X Y Z : L.Spool} {F U : Pattern L.Z}
variable {f : L.Z → Mor X.gen Y.gen} {g : L.Z → Mor Y.gen Z.gen}

/-- Display operator. -/
def dispatch (X Y : L.Spool) (f : L.Z → Mor X.gen Y.gen) : L.Z → Mor X.tag Y.tag :=
  fun x => X.send Y (f x)

def Crafted (X Y : L.Spool) (f : L.Z → Mor X.gen Y.gen) : Prop :=
  L.denoms.Sends (X.dispatch Y f)

def Tests (X Y : L.Spool) (F : Pattern L.Z) (f : L.Z → Mor X.gen Y.gen) : Prop :=
  L.denoms.Rings F (X.dispatch Y f)

def Cuts (X Y : L.Spool) (U : Pattern L.Z) (f : L.Z → Mor X.gen Y.gen) : Prop :=
  L.denoms.Blade U (X.dispatch Y f)


/-- Upper and lower gate comparisons. -/
structure Stamp (X : L.Spool) (F U : Pattern L.Z) (d : L.Z → Mor X.gen X.gen) : Prop where
  tests : X.Tests X F d
  trim : L.denoms.Cleaver U (X.dispatch X d)

omit [SecondCountableTopology T.K] in
lemma dispatch_seq (X Y Z : L.Spool) (f g) :
    X.dispatch Z (fun x => f x ≫ₐ g x) =
      fun x => (X.dispatch Y f) x ≫ₐ (Y.dispatch Z g) x :=
  funext fun _ => X.send_seq ..

omit [SecondCountableTopology T.K] in
lemma dispatch_wr (X Y Z : L.Spool) (f) :
    (X.tensor Z).dispatch (Y.tensor Z) (fun x => f x ▷ₐ Z.gen) =
      fun x => X.dispatch Y f x ▷ₐ Z.tag :=
  funext fun _ => X.send_wr ..

omit [SecondCountableTopology T.K] in
lemma dispatch_wl (X Y Z : L.Spool) (g) :
    (X.tensor Y).dispatch (X.tensor Z) (fun x => X.gen ◁ₐ g x) =
      fun x => X.tag ◁ₐ Y.dispatch Z g x :=
  funext fun _ => Y.send_wl ..

lemma Tests.crafted (h : X.Tests Y F f) : X.Crafted Y f :=
  h.1

variable [L.BenchKit]
open Wires.Denoms

lemma Crafted.seq (h : X.Crafted Y f) (k : Y.Crafted Z g) :
    X.Crafted Z (fun x => f x ≫ₐ g x) := by
  rw [Crafted,dispatch_seq X Y Z]
  exact Sends.seq h k

lemma Crafted.strict (h : X.Crafted Y f) (x) : X.h.Strict Y.h (f x) :=
  (X.strict_send Y _).mp (Sends.strict h x)

lemma Crafted.constant {c} (hc : X.h.Strict Y.h c) :
    X.Crafted Y (fun _ => c) :=
  Sends.horizontal ((X.strict_send Y _).mpr hc)


lemma Crafted.wr (h : X.Crafted Y f) (Z) :
    (X.tensor Z).Crafted (Y.tensor Z) (fun x => f x ▷ₐ Z.gen) := by
  erw [Crafted,dispatch_wr]
  exact Sends.wr h _

lemma Crafted.wl (k : Y.Crafted Z g) (X : L.Spool) :
    (X.tensor Y).Crafted (X.tensor Z) (fun x => X.gen ◁ₐ g x) := by
  erw [Crafted,dispatch_wl]
  exact Sends.wl k _

lemma Crafted.inverse (h : X.Crafted Y f) {g}
    (a : ∀ x, f x ≫ₐ g x = aid _) (b : ∀ x, g x ≫ₐ f x = aid _)
    (s : ∀ x, Y.h.Strict X.h (g x)) :
    Y.Crafted X g :=
  Sends.inverse h
    (fun x => by rw [dispatch,dispatch, ← X.send_seq, a, X.send_aid])
    (fun x => by rw [dispatch,dispatch, ← Y.send_seq, b, Y.send_aid])
    (fun x => (Y.strict_send X _).mpr (s x))

lemma Tests.post (h : X.Tests Y F f) (k : Y.Crafted Z g) :
    X.Tests Z F (fun x => f x ≫ₐ g x) := by
  rw [Tests,dispatch_seq X Y Z]
  exact Rings.post h k

lemma Crafted.pre (h : X.Crafted Y f) (k : Y.Tests Z F g) :
    X.Tests Z F (fun x => f x ≫ₐ g x) := by
  rw [Tests,dispatch_seq X Y Z]
  exact Sends.pre h k


lemma Tests.wr (h : X.Tests Y F f) (Z) :
    (X.tensor Z).Tests (Y.tensor Z) F (fun x => f x ▷ₐ Z.gen) := by
  erw [Tests,dispatch_wr]
  exact Rings.wr h _

lemma Cuts.wr (h : X.Cuts Y U f) (hz : Z.Pos) :
    (X.tensor Z).Cuts (Y.tensor Z) U (fun x => f x ▷ₐ Z.gen) := by
  erw [Cuts,dispatch_wr]
  exact Blade.wr h (by rwa [Z.size_tag])

open Wires
variable {Ω : Claim L.ground}

def posed (X Y : L.Spool) (f : L.Z → Mor X.gen Y.gen) :=
  extPose (W := L.wires) (X.dispatch Y f)

structure Sings (X Y : L.Spool) (F U : Pattern L.Z) (Ω : Claim L.ground)
    (f : L.Z → Mor X.gen Y.gen) : Prop where
  tests : X.Tests Y F f
  awake : L.wires.Awake U Ω (X.posed Y f)

structure Nods (X Y : L.Spool) (U : Pattern L.Z) (Ω : Claim L.ground)
    (f : L.Z → Mor X.gen Y.gen) : Prop where
  cuts : X.Cuts Y U f
  asleep : L.wires.Asleep U Ω (X.posed Y f)

lemma Crafted.posed_seq (h : X.Crafted Y f) (k : Y.Crafted Z g) :
    X.posed Z (fun x => f x ≫ₐ g x) =
      fun x y => X.posed Y f x y ≫ₐ Y.posed Z g x y := by
  rw [posed,dispatch_seq X Y Z]
  exact Sends.ext_seq h k

lemma Crafted.posed_wr (h : X.Crafted Y f) (Z : L.Spool) :
    (X.tensor Z).posed (Y.tensor Z) (fun x => f x ▷ₐ Z.gen) =
      fun x y => X.posed Y f x y ▷ₐ Z.tag := by
  erw [posed,dispatch_wr]
  exact Sends.ext_wr h Z.tag

lemma Sings.pre (k : Y.Sings Z F U Ω g) (h : X.Crafted Y f) :
    X.Sings Z F U Ω (fun x => f x ≫ₐ g x) := by
  refine ⟨h.pre k.tests,?_⟩
  rw [h.posed_seq k.tests.crafted]
  exact k.awake.pre k.tests.1.admits.strict (Sends.admits h).strict

lemma Sings.post (h : X.Sings Y F U Ω f) (k : Y.Crafted Z g) (hz : Y.h.rank ≤ Z.h.rank) :
    X.Sings Z F U Ω (fun x => f x ≫ₐ g x) := by
  refine ⟨h.tests.post k,?_⟩
  rw [h.tests.crafted.posed_seq k]
  exact h.awake.post h.tests.1.admits.strict (Sends.admits k).strict
    (by rwa [Y.size_tag,Z.size_tag])

lemma Sings.wr (h : X.Sings Y F U Ω f) (hz : Z.h.rank = 1) :
    (X.tensor Z).Sings (Y.tensor Z) F U Ω (fun x => f x ▷ₐ Z.gen) := by
  refine ⟨h.tests.wr Z,?_⟩
  rw [h.tests.crafted.posed_wr]
  exact h.awake.wr h.tests.1.admits.strict (Z.size_tag.trans hz)

lemma Nods.wr (h : X.Nods Y U Ω f) (hz : Z.h.rank = 1) :
    (X.tensor Z).Nods (Y.tensor Z) U Ω (fun x => f x ▷ₐ Z.gen) := by
  refine ⟨h.cuts.wr (zero_lt_one.trans_eq hz.symm),?_⟩
  rw [Crafted.posed_wr h.cuts.1]
  exact h.asleep.wr h.cuts.1.admits.strict (Z.size_tag.trans hz)

lemma Sings.stamp {d} (h : X.Sings X F U Ω d)
    (r : ∀ ε : ℝ, 0 < ε →
      ∃ (Y Z : L.Spool) (i : L.Z → Mor Y.gen X.gen)
        (p : L.Z → Mor X.gen Z.gen),
        Y.Crafted X i ∧ X.Crafted Z p ∧
        Y.Nods Z U Ω (fun x => i x ≫ₐ d x ≫ₐ p x) ∧ X.h.rank < Y.h.rank + ε) :
    X.Stamp F U d ∧
      ∀ z, U z = 0 →
        L.wires.Capped (L.ground.D U z 1) (Ω z 1) (X.send X (d z)) := by
  suffices b : L.denoms.Bites U Ω (X.posed X d) by
    refine ⟨⟨h.tests,h.tests.1,b.shield h.awake h.tests.1.admits,b.trims⟩,fun z hz => ?_⟩
    have c := b.capped h.awake h.tests.1.admits z 1 (by simpa)
    rw [posed,h.tests.1.ext_one] at c
    exact c
  intro ε he
  obtain ⟨Y,Z,i,p,hi,hp,c,e⟩ := r _ he
  have a := c.asleep
  have b : L.denoms.Has U (Y.posed Z (fun x => i x ≫ₐ d x ≫ₐ p x)) := c.cuts.2
  rw [hi.posed_seq (h.tests.crafted.seq hp),h.tests.crafted.posed_seq hp] at a b
  exact ⟨_,_,_,_,Sends.admits hi,Sends.admits hp,b,a,by rwa [X.size_tag,Y.size_tag]⟩

end Spool
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
