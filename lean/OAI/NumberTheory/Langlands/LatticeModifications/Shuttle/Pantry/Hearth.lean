module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Heats

/-!
# Igniting the heater from single-tick spark certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open Probe CategoryTheory.Functor Stem

variable {ι : Type} {d : ι → ℕ} {m : ℤ}
variable {I : Type} {U : UFrame I} [RoofLaw] [BUP.Law] [U.CI]
variable {b c : Bay U}
variable {R D : DGCat.{0}} [Stable R] [Stable D]
variable {r : Run ι m} {P : Price D.triCat}
variable {W : Price (Probe.cat ℚ d c.sea).triCat}

namespace Pantry

variable (p : Pantry R.triCat) (F : Enh R b.germ)

/-- A spark at tick n. e is the fee predicate on possible new deficits.
u is the required auxiliary cut at that tick. -/
def Spark (n : ℕ) (u : b.sea.Obj) (e : b.germ.Obj → Prop) : Prop :=
  ∀ X, p.stored n X →
  ∀ H, b.Tickets H u →
  ∀ D, b.germ.triCat.ext (F.h.obj X) H D →
  ∃ G D', p.portion n G ∧ b.germ.triCat.ext (F.h.obj G) D D' ∧ e D'

/-- Price of auxiliary probe. -/
abbrev Temp (b : Bay U) (d : ι → ℕ) :=
  ℕ → Price (Probe.cat ℚ d b.sea).triCat

variable (t : Temp b d) (g : b.Ride c (SubLine.shape d r.patch))
variable (N : ℕ ⥤ (Probe.cat ℚ d b.sea).Obj)

def HotCoal : Prop :=
  ∀ n, r.Hot n → ∀ {H} (f : H ⟶ N.obj (n+1)),
    Leg (t (n+1)).toCuts (r.θ (n+1)) f →
    p.Spark F n (H.ob (corner d 0)) (fee r c.price c.arch g.glass n)

variable (S : R.Obj ⥤ D.Obj) (Y : ℕ ⥤ R.Obj)
variable (a : Theater r.patch P W c.arch (Probe.cat ℚ d c.sea))

/-- Compatibility at seed inputs. -/
structure Alight : Prop where
  center : Nonempty ((N ⋙ (Probe.eval ℚ d b.sea 0) ⋙ b.arch.h) ≅
    (Y ⋙ F.h) ⋙ b.sail.h)
  joint : Nonempty ((N ⋙ loopRide g.low (Probe.shape ℚ d)) ≅
    (Y ⋙ S) ⋙ a.joint)

/-- The probe ride handles auxiliary legs uniformly over the patch. -/
structure Warm : Prop where
  expanding : Leg.Expanding (fun n => (t n).toCuts) r.θ
  transfer {n} (x : SubLine d r.patch) {A B} {f : A ⟶ B} :
    Leg (t n).toCuts (r.θ n) f →
    Leg (a.localPrice (r.center n)) (r.θ n)
      (((g.stop x).post (Probe.shape ℚ d)).h.map f)
  cabin : c.arch.comp (vert c.sea (corner d (0 : ι → ℚ))).enh = a.scene


variable {p F t g N S Y a}

open scoped ZeroObject

private lemma cold (n : ℕ) {u e} (h : ∀ D, e D) : p.Spark F n u e := by
  intro _ _ _ _ D _
  obtain ⟨Z,_,tr⟩ := b.germ.triCat.cone (0 : F.h.obj 0 ⟶ D)
  exact ⟨0,Z,.zero,tr.ext,h Z⟩

-- Speeds defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma ignite (hot : p.HotCoal F t g N)
    (al : Alight F g N S Y a) (wa : Warm t g a) :
    p.Heater S F g.glass c.price a Y := by
  obtain ⟨A,f,l⟩ := Leg.chain wa.expanding N
  obtain ⟨H,u,w,h⟩ := relay g f (corner d 0) al.center.some
  refine ⟨H,u,a.opening r.timing (u := whiskerRight f (loopRide g.low _)) ?_
    al.joint.some ?_, ?_⟩
  · exact fun n x => (wa.transfer x (l n)).echo
      (Echo.route (loop_vert g.low _ x).symm _)
  · have e : cabin c (SubLine.shape d r.patch) (corner d (0 : ι → ℚ)) = a.screen := by
      unfold cabin Theater.screen
      rw [wa.cabin]
    exact w.trans (Echo.reroute (eqToIso e) _)
  · intro n X x D k
    have s : p.Spark F n ((A.obj (n+1)).ob (corner d 0))
        (fee r c.price c.arch g.glass n) := by
      by_cases z : r.Hot n
      · exact hot n z _ (l _)
      · exact cold _ (fun _ w => absurd w z)
    exact s X x _ (h _) D k

end Pantry

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
