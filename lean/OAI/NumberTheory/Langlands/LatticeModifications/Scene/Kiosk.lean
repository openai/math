module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.IssueRise
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Selling to two tills

Suppose a quote below two counters leads to a till for the quote,
but we don't have (all of) `Valid` there. We can nonetheless compare
payments between the two upper counters by the piecewise-signature
argument of `Cross`. It's enough to have `Ready` at the lower till
(to drive generation), and arrows from a *common* showcase to the two
upper tills through deferral, comparing the same lifted marks. We call
the marked site a kiosk.

The main lemma is `Kiosk.Crosses.tender_iff`. From a seed in the kiosk
for a (bare) scene, we can define what it means to pay an eligible script
of the kiosk, even without specifying a crossing. But for each crossing
this is precisely tender in the ordinary sense using the seed and script
transported to that upper till.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory Lab DG Collapse

variable {σ τ : Type} {L : Lab σ} {M : Lab τ}

/-- Data: common venue, seed and individual marks. -/
structure Kiosk (A : Scene L) (d : Direction L) where
  board : Lab d.desk.ι
  home : Venue board
  seed : A.seed.Rep home.C.Obj
  mark : d.desk.E → Mark home.C

namespace Kiosk

variable {A : Scene L} {d : Direction L} {e : Direction M}
  (K : A.Kiosk d)

/-- Ready with the help of one displaying till. -/
def Ready : Prop :=
  Finite σ ∧ d.old.Safe L K.board ∧
  ∃ (dim : ℕ) (S : Till d) (F : K.home.C ⟶ S.home.C),
    S.Ready dim ∧ S.Showcase K.home F ∧ ∀ c, (K.mark c).BacksMap (S.mark c) F


/-- Coherent signature. -/
def Earns (s : d.desk.Script) (x : K.home.C.Obj → ℂ) : Prop :=
  IsCharge (C := K.home.C.triCat) x ∧
  ∀ c a, (c,a) ∈ s → ∀ n : ℕ, 0 < n →
    K.home.Sign (K.mark (n • c)) (Venue.symbol a) x

/-- Tender over the kiosk (including existence of earnings). -/
def Pays (m : Seal.Mode) (s : d.desk.Script) (y : (A.sec m).C.Obj → ℂ) : Prop :=
  ∃ x, K.Earns s x ∧ A.Tender m K.home d.old K.seed x y

/-- Crossing to one upper till. -/
def Crosses (f : d.desk.Hom e.desk) (T : Till e) (g : A.seed.Rep T.home.C.Obj) : Prop :=
  ∃ (G : K.home.C ⟶ (T.home.defer K.board f.route).C) (r : ℝ),
    K.home.Leg (T.home.defer K.board f.route) K.board (.id _) (.id _) G r ∧
    Nonempty (K.seed.post G.h ≅ g.post (T.home.delay K.board f.route).h) ∧
    ∀ c, ∃ n, (K.mark c).BacksMap n G ∧
      Mark.Trace (T.home.deferCat K.board f.route).bup (fun _ => T.mark (f.depth c)) n

variable {K} {s : d.desk.Script} [Price.InitialAPI]

theorem Earns.eq {x y} (a : K.Earns s x) (b : K.Earns s y)
    (u : K.Ready) (w : d.desk.Sound s) : x = y := by
  obtain ⟨-, -, _,_,_, t,sh,pool⟩ := u
  funext X
  refine sh.by_pieces t w (fun Z => x Z = y Z) ?_ ?_ ?_ X
  · exact fun _ z => (IsCharge.isZero a.1 z).trans (IsCharge.isZero b.1 z).symm
  · intro _ _ _ g h i
    rw [a.1 i,b.1 i,g,h]
  · intro c v h n hn
    exact ⟨_,pool _,fun Y z => (a.2 _ _ h _ hn Y z).trans (b.2 _ _ h _ hn Y z).symm⟩

variable [BookLaw] [SealLaw] {m : Seal.Mode}

/-- Comparing to any upper till. -/
theorem Crosses.tender_iff {p : Route σ τ} {f : d.desk.Hom e.desk}
    {T g} (h : K.Crosses f T g)
    (a : A.Ready) (u : K.Ready) (b : d.Pass e p f)
    {dim} (t : T.Valid dim) (c : d.Eligible s) {z} :
    A.Tender m T.home (e.old.comp p) g (T.register.pay (f.script s)) z ↔
      K.Pays m s z := by
  have u' := u
  obtain ⟨fin,k,_,_,_, Lwr,v,-⟩ := u'
  obtain ⟨G,r,l,⟨i⟩,pool⟩ := h
  have hz := v.right t.toReady b
  have ha : T.home.Through (f.route (d.old L.base)) (T.register.pay (f.script s)) := by
    change T.home.Through ((f.route.comp d.old) L.base) _
    rw [b.through]
    exact t.register.through_pass b Lwr.direction c
  have hm := k.maps_closed (L.tube_subset_ctube L.base_mem)
  have hb := hz.late_at hm ha
  have h0 := ha.at_base hz hm
  rw [← b.through, ← hz.collect h0,
      a.tender_leg (hz.restrict k) (hz.staffed.license k) (hz.leg.restrict k) hb]
  let x := G.collect r (T.home.late K.board f.route (T.register.pay (f.script s)))
  have earn : K.Earns s x := by
    refine ⟨hb.isCharge.collect _ _, ?_⟩
    intro d' cost hd j hj
    obtain ⟨n,ng,trace⟩ := pool (j • d')
    refine l.sign v.staffed hz.staffed.here ng ?_
    rw [Venue.promote_id]
    apply hz.sign h0 trace (v := d.desk.v (j • d')) _ (t.law.self _)
    · rw [Venue.promote_symbol b.at_zero,map_nsmul]
      apply t.ink (f.sound c.sound) _ hj
      exact f.mem_script.mpr ⟨_,_,hd,rfl,rfl⟩
    · rw [← f.v]
      exact t.moves _
  have leg := a.tender_leg (m := m) (z := z) (g := K.seed)
    (v.staffed.license k) (hz.staffed.license k) (l.restrict k) hb
  constructor
  · exact fun h => ⟨x,earn,leg.mpr (h.of_iso i.symm)⟩
  · rintro ⟨y,hey,ty⟩
    have tx := (hey.eq earn u c.sound) ▸ ty
    exact (leg.mp tx).of_iso i

variable {p : Route σ τ} {f : d.desk.Hom e.desk} {dim : ℕ}

/-- The same criterion, for crossing to a passbook of another scene. -/
theorem Crosses.issue_iff {B : Scene M} {Q : B.Passbook e} {i : Graph.Map A.seed B.seed}
    (h : K.Crosses f Q.till (Q.seed.pre i))
    (a : A.Ready) (u : K.Ready) (b : d.Pass e p f)
    {n} (w : (B.sec n).Staffed) (t : Q.Valid n dim) (c : d.Eligible s) {z} :
    A.Tender m (B.sec n) p ((B.gen n).pre i)
      (Q.issue n (f.script s)) z ↔
      K.Pays m s z := by
  obtain ⟨fin,_,_,_,_,ts,-⟩ := (show K.Ready from u)
  rw [a.tender_pre (w.license b.safe) t.license i
    (t.valid.register.through_pass b ts.direction c) (t.tender _)]
  exact h.tender_iff a u b t.valid c

/-- Comparing to a passbook at the same scene; both width routes here are
the respective width inclusions. -/
theorem Crosses.pays {e : Direction L} {f : d.desk.Hom e.desk} {P : A.Passbook e}
    (h : K.Crosses f P.till P.seed)
    (a : A.Ready) (u : K.Ready) (b : d.Pass e (.id _) f)
    (t : P.Valid m dim) (c : d.Eligible s) :
    K.Pays m s (P.issue m (f.script s)) := by
  apply (h.tender_iff a u b t.valid c).mp
  exact t.tender _

end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
