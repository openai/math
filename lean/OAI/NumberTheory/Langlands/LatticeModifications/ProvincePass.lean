module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Lodge.Ball
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Leak

/-!
# Honoring the fare
-/
public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ward
open AG Wall

variable {R : Roster} {S : Wall.Shape R} {O : Layer S} {M : Farm O}
  {X : Type*} [TopologicalSpace X] {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface X A} {D : Set X} {w : Ward M X}

private lemma leakHere (h : w.Upper P D) {a b : VDivR M.param} {J} {k : ℝ}
    (pj : J ∈ M.special.gd.weak) (pc : J - w.polar b ∈ M.special.gd.weak)
    (hk : 0 < k) (e : VDivR.Effective (a + k • VDivR.scalar _ - b)) :
    rk (w.tab P D b) - rk (w.tab P D a) ≤ w.depth * k * w.bill J b a := by
  have t := mul_pos h.depth_pos hk
  have f (d) : P.Forms (w.tab P D d) D (w.fee d) := h.rich.forms (h.soft d)
  apply le_trans _ ((h.tail b a pj pc).gap_le t.le ((f b).lower t.le |>.mono (f a) ?_))
  · rw [gap_eq]
    exact sub_le_sub (rk_mono le_sup_left) le_rfl
  intro x hx
  have m := h.add (a + k • VDivR.scalar _ - b) b x hx
  rw [sub_add_cancel, h.add _ _ x hx, h.smul _ _ x hx, h.scalar x hx] at m
  linarith [h.effective e x hx]

end OAI.NumberTheory.Langlands.LatticeModifications.Ward

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Wall AG Campaign

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} [Serre.Available.{0}]

namespace Ride

variable {H : Fleet R p} {fit : l.Quake → Prop}
  {d : Ride H fit} {Z : Finset ℕ} {σ : Type}
  {J : Type} [Fintype J] [DecidableEq J] {Q : Wall.Shape (l.roster J)}
  {B : Bunker Q}

namespace Lodge

variable [WarrantLaw.{0,0}] {r : d.Lodge Z σ B} {A : Badges}
  (ok : d.ok Z A) (hv : d.box.valid A)

namespace Stage
variable {i : B.I} (u : r.Stage i)

omit [WarrantLaw] in
private lemma one : (u.atWord ok).σ = 1 := d.t.sigma A

private lemma upper :
    (u.atWord ok).Upper (d.box.surface A hv) (d.r.Home d.U A) :=
  (u.warrant ok hv).upper (u.w.home ..)

include ok hv u in
private lemma leak (a b : B.Fee i) {J' : B.Line i} {k : ℝ}
    (pj : J' ∈ (B.M i).special.gd.weak)
    (pc : J' - r.estate.H i (r.L.width d.t A) b ∈ (B.M i).special.gd.weak)
    (hk : 0 < k) (e : VDivR.Effective (a + k • VDivR.scalar _ - b)) :
    rk (d.still r.L A (B.fee i b)) - rk (d.still r.L A (B.fee i a)) ≤
      B.depth i * k * Bunker.Estate.overhead r.ledger i a b J' := by
  rw [u.still_eq ok hv, u.still_eq ok hv]
  apply le_trans (Ward.leakHere (u.upper ok hv) pj pc hk e)
  rw [Ward.bill, u.one, one_mul,
    show (u.atWord ok).depth = _ from u.depth,
    show (u.atWord ok).C = _ from u.crop,
    Bunker.Estate.overhead, Finset.sum_filter]

variable (s : r.Ready) (hh : r.L.Honest) (base : d.Base)
  (w : r.estate.L i (r.L.width d.t A) ∈ (B.M i).special.gd.weak)
include s hh base w

private lemma full : (u.atWord ok).Full (d.box.surface A hv) (d.r.Home d.U A) where
  toUpper := u.upper ok hv
  shelf := by
    rw [u.one, one_mul, show (u.atWord ok).C = _ from u.crop,
      show (u.atWord ok).L = r.estate.L i (r.L.width d.t A) from rfl,
      ← s.sound.gross s.paid]
    change Surface.Shelf _ _ (r.L.O.gross _)
    rw [hh.harvest _ ok.slots]
    exact base.shelf A ok.sub
  weak := w

include ok hv u in
private lemma pay (a : B.Fee i) (h : VDivR.Effective a)
    (p : r.estate.H i (r.L.width d.t A) a ∈ (B.M i).special.gd.weak) :
    rk (d.still r.L A (B.fee i a)) =
      (r.estate.orchard r.ledger).pay (r.L.width d.t A) (B.fee i a) := by
  rw [u.still_eq ok hv,
    (u.full ok hv s hh base w).price h p, u.one ok, one_mul,
    show (u.atWord ok).C = _ from u.crop,
    show (u.atWord ok).depth = _ from u.depth, s.sound.pay s.paid]
  rfl

end Stage

include ok in
private lemma Ready.fare (s : r.Ready) (hh : r.L.Honest) (base : d.Base) :
    d.Fare r.L A := by
  have hv := base.valid A ok.sub
  have := s.sound.neBot
  constructor
  · intro a p n
    have weak : r.L.O.weak (r.L.width d.t A) 0 :=
      hh.free (hh.width d.climate.toLegal (d.valid.sub ok.sub).1
        ok.slots)
    obtain ⟨i,⟨u⟩,⟨eq,p'⟩,_,w⟩ :=
      (s.high.and ((s.sound.eventually_weak p).and (s.sound.eventually_weak weak))).exists
    rw [s.sound.rep_zero, r.estate.H_zero] at w
    rw [← show _ = a from eq] at n ⊢
    exact u.pay ok hv s hh base w _ ((s.sound.fee_nonneg _).mp n) p'
  · intro a b w p _ _
    obtain ⟨i,⟨u⟩,a,b,j,k,rfl,rfl,_,hk,e,pj,pc,bound⟩ :=
      (s.high.and (s.sound.eventually_leak s.paid p)).exists
    exact (u.leak ok hv a b (GD.positive_weak pj) (GD.positive_weak pc) hk e).trans bound.le
  · intro _ a p k hk
    obtain ⟨i,⟨u⟩,eq⟩ := (s.high.and (s.sound.eventually_has p)).exists
    rw [← show _ = a from eq, u.fee_eq ok, u.still_eq ok hv]
    exact congrFun ((u.warrant ok hv).tab_eq (u.w.below _ _ _ _ hk)) _

end Lodge
end Ride

lemma Fleet.awake_of_rider
    [WarrantLaw.{0,0}] [HaveLayout] [RecitalLaw.{0,1,0}]
    [Bunker.EstateAPI l.ground]
    {H : Fleet R p} {fit : l.Quake → Prop} {P : Legend.Patch l} {T}
    (box : Fleet.BoxLaw.{0} H T) (shelf : H.ShelfLaw l fit) (rider : H.Rider fit P) :
    H.Awake fit P T where
  base d := d.base box shelf
  housed d Z _ L openAt := by
    by_cases ex : ∃ A, d.ok Z A
    · obtain ⟨s⟩ := rider d L openAt ex
      have b := d.base box shelf
      exact d.welcome _ box openAt.honest
        (fun _ ok => s.fare ok openAt.honest b) (s.program b)
    · exact ⟨fun h => (ex ⟨_,h⟩).elim, fun h => (ex h).elim⟩
  mix d _ _ L openAt ex := by
    obtain ⟨s⟩ := rider d L openAt ex
    have := openAt.fin
    exact s.sound.mixable s.paid

end OAI.NumberTheory.Langlands.LatticeModifications
