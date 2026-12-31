module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker.Focal.FocalShift

/-!
# Matching Era calendars

Choose the second agenda (below, 'upstairs') on exactly
the first tray sequence. And on *any* two calendars on this deck:
the literal buoys are eligible at the same times. Even mass
is the same, up to exact change of units (which we've allowed
to differ upstairs). Priming, fitting hypotheses as indicated.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris

open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {I : Type} {U : UFrame I}

variable {P : Stay W} {d : Deck U} {m : entries P.seat I}
  {y : ℕ → S.QuakeShape} {t : Terrain P.l y} {g : Face}

/-- Inserting a tray sequence with the right tail preserves eligibility. -/
lemma match_rank {R : Theme I} {n : R.Records} (e : n.tray =ᶠ[U.f] d.tray)
    (r : (P.pulp t).RankDeck g d m) :
    (P.pulp t).RankDeck g d (matchTo n m) :=
  ⟨r.toOnDeck,r.ok.toOK,e,r.ok.scale⟩

/-- Match a rank calendar upstairs, with literal tray agreement. -/
theorem match_calendar [VelocityKit.{0}] [Theme.GrowLaw] (J : Balcony P)
    (r : (P.pulp t).RankDeck g d m) (u : d.Under J.face)
    (h : (J.stay.pulp t).Viable) :
    ∃ n, (J.stay.pulp t).RankDeck g d (matchTo m n) := by
  obtain ⟨n,ok,-⟩ := Theme.GrowLaw.extend u.valid u.nonempty (h.can u) ∅ (by simp) (by simp)
  exact ⟨n,match_rank r.ok.tray ⟨⟨r.ne,u,r.covers⟩,ok⟩⟩

private lemma pixel_ratio (h : (P.pulp t).Fits) {a : Col} (ha : a ∈ P.face) :
    P.sched.pixel a = P.vol * t.sched.pixel a := by
  have ul := (h.brief (.id (⟨pure ()⟩ : UFrame Unit))).quotients.lim a ha
  exact (div_eq_iff (t.sched.ratio_pos {(default : Badge) with col := a}).ne').1
    (tendsto_nhds_unique tendsto_const_nhds ul)

private lemma regulator (h : (P.pulp t).Fits) (s : g ⊆ P.face)
    (q : Fuel) (T : Tray) (a : Marker) (f : a.For g) :
    (q.regulator P.sched T).unit a = P.vol ^ g.slots.card *
      (q.regulator t.sched T).unit a := by
  rw [q.regulator_unit,q.regulator_unit,q.scale_unit,q.scale_unit,mul_left_comm (P.vol ^ _)]
  congr 1
  have e : a.word.card = g.slots.card :=
    (Finset.card_image_of_injective a.slots (f := a.token)
      (fun _ _ h => congrArg Token.slot h)).trans (congrArg _ f.1)
  rw [← e, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c hc => pixel_ratio h (s ?_)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact f.2.2.2 _ hc _ _ rfl

/-- Marker-unit change to donor units (works on subfaces too). -/
theorem to_donor (h : (P.pulp t).Fits) {f : Face}
    (r : (P.pulp t).RankDeck f d m) (s : g ⊆ P.face)
    {z : Sticker I} (hz : z.Focal (m.station U g)) :
    ∀ᶠ i in U.f, (m.station U g).unit z.mark i = P.vol ^ g.slots.card *
      ((W.bg.fuel S).regulator t.sched (d.tray i)).unit (z.mark i) := by
  filter_upwards [r.ok.tray,r.ok.scale,hz.forMark,hz.marked,hz.allowed.valid] with i e p a b c
  rw [← regulator h s _ _ _ a]
  change _ = ((W.bg.fuel S).regulator (P.pulp t).sched _).unit _
  rw [← h.price]
  refine Finset.prod_congr rfl fun k hk => p k ?_
  rw [← e]
  exact c (b.1.subset hk)

variable [Reamp.{0}]

/-- Auxiliaries really have annual rank intrinsic to the wires.
In particular it is common through any donor turn. -/
lemma year_rank (A : Seat W) (X : W.bg.N.op) :
    A.year.rank X = A.sys.op.mass X :=
  (A.dress.armor.rank () (A.dress.expand X)).symm.trans
    ((A.dress.port.mass_eq X).symm.trans (A.dress.direct.base.mass_eq X).symm)

variable {J : Balcony P} {n : entries J.seat I} {z : Buoy I W.bg.N.op}

/-- Change of width wages on *every* buoy. -/
theorem Tender.cross {c : ℝ} (h : Tender U P.seat m z g c)
    (fp : (P.pulp t).Fits) (r : (P.pulp t).RankDeck g d m)
    (fj : (J.stay.pulp t).Fits) (s : (J.stay.pulp t).RankDeck g d n) :
    Tender U J.seat n z g (c * (J.stay.vol / P.vol) ^ g.slots.card) := by
  have l : z.toSticker.Focal (n.station U g) :=
    h.focal.byTray (.id U) ((r.ok.tray.and s.ok.tray).mono fun _ ⟨e,f⟩ => e.trans f.symm)
  refine ⟨l,(h.limit.mul_const _).congr' ?_⟩
  filter_upwards [to_donor fp r r.sub h.focal,to_donor fj s s.sub l] with i a b
  have e : P.seat.year.rank (z.aux i) = J.seat.year.rank (z.aux i) := by
    rw [year_rank,year_rank,P.turn.op.mass_eq,J.turn.op.mass_eq]
  rw [a,b,e,div_pow]
  have u : P.vol ^ g.slots.card ≠ 0 := pow_ne_zero _ (P.pulp t).vol_pos.ne'
  field_simp

lemma valid_iff {A : Seat W} {m : entries A I} {p : (A.years I).Buttons} {s}
    (h : Primed U p s g m) :
    z.Valid ((A.years I).harbor U g m) ↔ ∃ c, Tender U A m z g c := by
  constructor
  · intro a
    obtain ⟨c,-,w⟩ := a.swell h
    exact ⟨c,a.focal,w⟩
  · rintro ⟨c,f,w⟩
    exact (buoy_valid h f w).1

theorem valid_iff_cross
    (fp : (P.pulp t).Fits) (r : (P.pulp t).RankDeck g d m)
    {p : (P.seat.years I).Buttons} {a} (h : Primed U p a g m)
    (fj : (J.stay.pulp t).Fits) (s : (J.stay.pulp t).RankDeck g d n)
    {q : (J.seat.years I).Buttons} {b} (i : Primed U q b g n) :
    z.Valid ((P.seat.years I).harbor U g m) ↔
      z.Valid ((J.seat.years I).harbor U g n) := by
  rw [valid_iff h,valid_iff i]
  exact ⟨fun ⟨_,c⟩ => ⟨_,c.cross fp r fj s⟩,
    fun ⟨_,c⟩ => ⟨_,Tender.cross (J := J.flip) c fj s fp r⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris
