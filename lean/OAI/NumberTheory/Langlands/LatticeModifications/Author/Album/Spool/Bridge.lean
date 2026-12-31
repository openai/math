module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Fly
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Delivers.CarrySquare

/-!
# Commitment through a bridge

Not only can we cross to a larger chamber in a year's payment;
we can do this **after** unfolding the width limit.
This adapts the `Maneuver` proof of `Fly`; the flat fare comparison
is an actual isomorphism, and respects the settled bills, without
having to specify how a scan representative of a crossing compares
to one from crossing the scan through that year's chosen maneuver.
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

open Snap

/-- Isomorphism itinerary: assembled from passes on this palette. -/
inductive Pathway (r : Spool x U V) (g : Face) (c : Seal.Mode) :
    (a a' : b.Snap) → ((r.finale g a c).C ⟶ (r.finale g a' c).C) → Prop
  | enter {a a' : b.Snap} {k} :
      Pass g a a' k → Pathway r g c a a' (r.enter g a g a' c)
  | comp {a a' a'' : b.Snap} {ψ ψ'} :
      Pathway r g c a a' ψ → Pathway r g c a' a'' ψ' → Pathway r g c a a'' (ψ ≫ ψ')
  | back {a a' : b.Snap} {ψ : (r.finale g a c).C ⟶ (r.finale g a' c).C} [IsIso ψ] :
      Pathway r g c a a' ψ → Pathway r g c a' a (inv ψ)

/-- Immediate analogue of `Snap.Bridge` on unfolded sections. -/
structure Bridge (border : Legend.Patch l) (g : Face) (j : ℕ) (J : S.Jog)
    (a a' : b.Snap) (c : Seal.Mode) (k : ℝ)
    (ψ : (r.finale g a c).C ⟶ (r.finale g a' c).C) : Prop where
  passport : (r.finale g a c).Passport (r.finale g a' c) (.id g) k ψ
  iso : IsIso ψ
  pathway : Pathway r g c a a' ψ
  delivers {B B' : Forecourt l} {O : B.Stage g} {O' : B'.Stage g} :
    O.Active border a.t j → O'.Active border a'.t j →
    (r.bill (a.angle j O) c).Delivers ((a.angle j O).compare (a'.angle j O') J)
      LinearMap.id (r.bill (a'.angle j O') c) ψ k

namespace Turning

open CategoryTheory.Langlands

open ChartBook.Bounty

variable {r} {g : Face} {j : ℕ} {J : S.Jog} {k : ℝ}

omit [Serre.Available] in
private theorem same_jog (jog : J.Runs g a.t a'.t j)
    {w v : b.Snap} (e : a.sight = w.sight) (e' : a'.sight = v.sight) :
    J.Runs g w.t v.t j := by
  change J.Runs g w.sight.2 v.sight.2 j
  rw [← e, ← e']
  exact jog

variable [LocalCore C] [SemTensor C] [TailTensor C] [DayLaw] [BookLaw]
    [AlbumLaw] [PrintLaw] [SealLaw] [Price.InitialAPI] (h : r.Turning border)
    (c : Seal.Mode)
include h

theorem pass (p : Pass g a a' k) (jog : J.Runs g a.t a'.t j) :
    r.Bridge border g j J a a' c k (r.enter g a g a' c) := by
  have s := (h.sale p.source p.target p.rate c).admit
  exact {
    passport := by simpa only [Face.route_self] using s.points.toPassport
    iso := h.iso p c
    pathway := .enter p
    delivers := by
      intro _ _ _ _ o o'
      rw [← g.extendTo_self]
      have x := p.source.admitted o
      have y := p.target.admitted o'
      exact (h.offer x y p.rate c jog p.deck).delivers
        s.source.ready s.source.staffed s.target.staffed (h.pays y c).toStable s.points }

private theorem track (j) (p : Track g a a') :
    r.Bridge border g j .still a a' c 1 (r.enter g a g a' c) :=
  h.pass c p.toPass (same_jog (a := a) (a' := a) (J := .still)
    ⟨rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩ rfl p.same)

private theorem keeps (p : Track g a a') {B : Forecourt l} {O : B.Stage g}
    (o : O.Active border a.t j) :
    (r.bill (a.angle j O) c).Carries (r.bill (a'.angle j O) c)
      (r.enter g a g a' c) 1 := by
  apply Delivers.carries
  refine Duet.enlarge ((h.track c j p).delivers o ((active_congr p.same).mp o)) ?_
  rintro _ _ ⟨_,_,⟨_,e⟩,rfl,rfl⟩
  exact congrArg _ (eq_of_heq e)

private theorem across (j : ℕ) (p : Sidestep g a a') :
    ∃ ψ, (r.finale g a c).Passport (r.finale g a' c) (.id g) 1 ψ ∧ IsIso ψ ∧
      Pathway r g c a a' ψ ∧
      ∀ {B : Forecourt l} {O : B.Stage g},
        O.Active border a.t j →
        (r.bill (a.angle j O) c).Carries (r.bill (a'.angle j O) c) ψ 1 := by
  obtain ⟨v,w,i,t,k⟩ := p
  have := h.iso i.toPass c
  have := h.iso t.toPass c
  have := h.iso k.toPass c
  have m := (h.track c j i).passport.inv.comp
    ((h.track c j t).passport.comp (h.track c j k).passport.inv)
  simp only [inv_one,one_mul] at m
  refine ⟨_, m, inferInstance,
    .comp (.back (.enter i.toPass)) (.comp (.enter t.toPass) (.back (.enter k.toPass))),
    fun {_ _} o => ?_⟩
  have v := (active_congr i.same).mpr o
  have w := (active_congr t.same).mp v
  have t' := (active_congr k.same).mpr w
  have first := (h.keeps c i v).inv one_ne_zero (h.pays (i.target.admitted o) c).toStable
  have last := (h.keeps c k t').inv one_ne_zero (h.pays (k.target.admitted w) c).toStable
  have s := (h.pays (k.source.admitted t') c).toStable
  simpa only [inv_one,one_mul] using first.comp ((h.keeps c t v).comp last s) s

theorem bridge_of_maneuver (jog : J.Runs g a.t a'.t j) (p : Maneuver g a a' k) :
    ∃ ψ, r.Bridge border g j J a a' c k ψ := by
  obtain ⟨v,w,i,t,p⟩ := p
  obtain ⟨_,f,_,pf,kf⟩ := h.across c j i
  obtain ⟨_,g,_,pg,kg⟩ := h.across c j t
  have z := h.pass c p (same_jog jog i.same t.same)
  have := z.iso
  have m := f.comp (z.passport.comp g.inv)
  rw [inv_one,mul_one,one_mul] at m
  refine ⟨_, m, inferInstance, pf.comp (z.pathway.comp pg.back), fun o o' => ?_⟩
  have v := (active_congr i.same).mp o
  have w := (active_congr t.same).mp o'
  exact Delivers.before (kf o) (kg o') (by simp) (by simp)
    (h.pays (p.target.admitted w) c).toStable (z.delivers v w)

theorem bridge (e : b.Enlisted border)
    (la : a.Lane g) (la' : a'.Lane g) (tempo : a.lastTempo = a'.lastTempo)
    (cross : P.Crosses U g a.t a'.t k)
    (jog : J.Runs g a.t a'.t j) :
    ∃ ψ, r.Bridge border g j J a a' c k ψ :=
  h.bridge_of_maneuver c jog (e.maneuver la la' tempo cross)

end Turning
end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
