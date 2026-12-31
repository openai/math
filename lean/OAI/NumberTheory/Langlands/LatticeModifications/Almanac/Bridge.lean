module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Hour
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.FareMono
import OAI.NumberTheory.Langlands.LatticeModifications.LeaseMono
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Bridges in an hour: the epoch calculation and diagonalization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor Filter _root_.Topology

namespace Finer

private lemma speed_le {n : ℕ} {E : Type} {P : Profile n E}
    {p u u' : ℝ} (hp : 0 ≤ p) {v w : P.Panel → ℝ}
    (hu : u ≤ u') (h : ∀ i, u * v i ≤ u' * w i) :
    ∀ i, u * P.boxWeight p v i ≤ u' * P.boxWeight p w i := by
  rintro (i | i)
  · cases i using Fin.cases with
    | succ i => rw [P.boxWeight_succ, P.boxWeight_succ]; exact h _
    | zero =>
      rw [P.boxWeight_zero, P.boxWeight_zero]
      generalize Fin.last _ = j
      cases j using Fin.cases with
      | zero => simpa
      | succ i =>
        rw [Fin.cases_succ,Fin.cases_succ,mul_left_comm u p,mul_left_comm u' p]
        exact mul_le_mul_of_nonneg_left (h _) hp
  · exact h _
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

private lemma contact_le {q : l.Quake} {v w : S.clock.Panel → ℝ} {x y : q.String false}
    {u u' d : ℝ} (hu : u ≤ u') (hu' : 0 < u')
    (h : ∀ i, u * v i ≤ u' * w i) (hd : 0 ≤ d)
    (c : q.Contact w d x y) : q.Contact v (u / u' * d) x y := by
  refine Tags.String.Box.mono c (fun _ _ e => Witt.Frame.ideal_anti <|
    div_le_div_of_nonneg_right e
      (Real.log_pos (Nat.one_lt_cast.mpr p.2.one_lt)).le) fun i => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hd
  rw [mul_comm _ (_ / _), div_mul_eq_mul_div, div_le_iff₀ hu', mul_comm _ u']
  unfold Arrangement.boxSpeed
  exact speed_le (Nat.cast_nonneg _) hu (fun _ => h _) i

lemma spot (r : Station I l y) (A : Badges) {x : ℕ}
    {f g : Fleck r.v x} {U : UFrame I} {u u' : ℝ}
    (h : Finer U f u g u') (hp : 0 < u') :
    ∀ᶠ i in U.f, ∀ᶠ d in atTop,
      r.spot A f i d ⊆ r.spot A g i (u/u'*d) := by
  filter_upwards [h.center] with i hi
  filter_upwards [eventually_ge_atTop 0] with d hd
  rintro P ⟨⟨hx,z,hz,c,m⟩,i⟩
  exact ⟨⟨hx,z,hi ▸ hz,contact_le h.price hp h.speed hd c,h.trace m⟩,i⟩

end Finer

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {X : I → WireSys B.N} {s : I → Shipment}
variable {o' : Outpost B} {l' : S.Scope o'.p} {a' : S.QuakeShape} {b' : Banner l' a'}
variable {D : Diary o b X s} {E : Diary o' b' X s}
  {U : UFrame I} {d : D.Plaint} {d' : E.Plaint}

variable {r : Route I} {t : Terrain l (fun _ => a)} {t' : Terrain l' (fun _ => a')}
  {A : Badges} {x x' : ℕ}

abbrev Diary.Local (D : Diary o b X s) := D.r.Actual (word s)

abbrev Diary.Gap (D : Diary o b X s) (U : UFrame I) (z z' : D.Local) :=
  Tendsto (fun i => gap (z i) (z' i) / (D.site U).fee i) (D.during U).f (𝓝 0)

/-- Use actual witnesses of mission shadowing (not necessarily canonical lifts). -/
def Bridge (D : Diary o b X s) (E : Diary o' b' X s)
    (U : UFrame I) (d : D.Plaint) (d' : E.Plaint) : Prop :=
  ∃ (x : Dispatch S X s) (z : D.Local) (z' : E.Local),
    (∀ᶠ i in U.f, swatch S X s i (x i)) ∧ D.r.Takes U x z ∧ E.r.Takes U x z' ∧
    D.Gap U (D.P.sale d) z ∧ E.Gap U z' (E.P.sale d')

namespace Bridge

private abbrev lhs (r : Route I) (x : Remote S X (fun i => (r.shipment i).x))
    (y : Remote S X (fun i => (r.shipment i).y)) (s : I → Shipment) : Dispatch S X s :=
  fun i => changeWord (B.Cuts S (X i)) _ ((r.shipment i).freight S _ (x i) (y i))

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma lhs_year {s t : Shipment} (h : s = t) (ht : t.Sound)
    {W : WireSys B.N} (x y) :
    t.Swatch S W (changeWord (B.Cuts S W) _ (s.freight S W x y)) := by
  subst t; rw [changeWord_self]; exact s.swatch_freight S W ht x y

omit [VelocityKit] [Serre.Available] in
private lemma shadow_change {W : WireSys B.N}
    {m : Mission W o l (fun _ => a)} {u v : Sigils}
    (e : u = v) {x : B.Cuts S W u} {z} (h : m.Shadow x z) :
    m.Shadow (changeWord (B.Cuts S W) v x) (fun i => redirect o S v (z i)) := by
  subst v
  simpa only [redirect, changeWord_self]

private lemma matches_epoch (h : D.P.Registered (D.during U) (D.here r) t)
    (hw : D.r.Works U) (x y) :
    (∀ᶠ i in U.f, swatch S X s i (lhs r x y s i)) ∧
    ∃ z : D.Local, D.r.Takes U (lhs r x y s) z ∧
      ∀ᶠ i in (D.during U).f, redirect o S _ (z i) =
        ((D.here r).shipment i).actual S o (D.r.lifted x i) (D.r.lifted y i) := by
  have e : ∀ᶠ i in U.f, r.shipment i = s i := (D.r.down U).eventually_iff.mp h.route
  refine ⟨?_, fun i => redirect o S _ ((r.shipment i.1).actual S o
    (D.r.lifted x i) (D.r.lifted y i)), ?_, ?_⟩
  · filter_upwards [e] with i hi
    exact lhs_year hi (hi ▸ r.sound h.part.cat i) _ _
  · filter_upwards [e,takes_freight hw r.shipment (hw.takes x) (hw.takes y)] with i hi hm
    exact shadow_change (congrArg Shipment.w hi) hm
  · filter_upwards [h.route] with i hi
    exact changeWord_again _ (congrArg Shipment.w hi) _

lemma epoch (h : D.P.Registered (D.during U) (D.here r) t)
    (h' : E.P.Registered (E.during U) (E.here r) t')
    (hw : D.r.Works U) (hw' : E.r.Works U)
    (d₁ : d.Valid (D.during U)) (d₂ : d'.Valid (E.during U))
    (hx : Twin D E U r t t' r.X (b.left d.port d.c) d.q.1 (b'.left d'.port d'.c) d'.q.1)
    (hy : Twin D E U r t t' r.Y (b.right d.port d.c) d.q.2 (b'.right d'.port d'.c) d'.q.2) :
    Bridge D E U d d' := by
  have := h.ci
  have := h'.ci
  obtain ⟨_,_,_,_,x,fx,fx',⟨_,_,px,-,jx⟩,_,_,px',sx',jx'⟩ := hx
  obtain ⟨_,_,_,_,y,fy,fy',⟨_,_,py,-,jy⟩,_,_,py',sy',jy'⟩ := hy
  obtain ⟨hs,z,hz,ez⟩ := matches_epoch h hw x y
  obtain ⟨-,z',hz',ez'⟩ := matches_epoch h' hw' x y
  refine ⟨_,z,z',hs,hz,hz',?_,?_⟩
  · have x₀ := h.sx d₁
    have y₀ := h.sy d₁
    have a := x₀.jet d₁.fits.left
    have c := y₀.jet d₁.fits.right
    refine h.pair_gap ?_ ?_ a.rank c.rank (h.sale_eq d) ez
    · exact x₀.settled.gap_scaled d₁.fits.left px.1 a jx (fx.spot _ _ px.1)
    · exact y₀.settled.gap_scaled d₁.fits.right py.1 c jy (fy.spot _ _ py.1)
  · have a := (h'.sx d₂).jet d₂.fits.left
    have c := (h'.sy d₂).jet d₂.fits.right
    refine h'.pair_gap ?_ ?_ jx'.rank jy'.rank ez' (h'.sale_eq d')
    · exact sx'.gap_scaled px' d₂.fits.left.1 jx' a (fx'.spot _ _ d₂.fits.left.1)
    · exact sy'.gap_scaled py' d₂.fits.right.1 jy' c (fy'.spot _ _ d₂.fits.right.1)

end Bridge

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Across.saturate [U.CI] {Y : I → Type*} [∀ i, Nonempty (Y i)] {K : Type*} [Countable K]
    (P : K → ∀ i, Y i → Prop)
    (h : Across U (fun V => ∃ y : ∀ i, Y i, ∀ k, ∀ᶠ i in V.f, P k i (y i))) :
    ∃ y : ∀ i, Y i, ∀ k, ∀ᶠ i in U.f, P k i (y i) := by
  obtain ⟨J,L,v,avg,o⟩ := h
  refine U.saturation (P := fun i k => P k i) fun s => avg.mpr ?_
  filter_upwards [o] with j hj
  obtain ⟨y,hy⟩ := hj
  have e : ∀ᶠ i in (v j).f, ∀ k ∈ s, P k i (y i) :=
    (eventually_all_finset s).mpr fun k _ => hy k
  exact e.mono fun i h => ⟨y i,h⟩

omit [VelocityKit] [Serre.Available] in
lemma Bridge.of_across [U.CI] (h : Across U (fun V => Bridge D E V d d')) : Bridge D E U d d' := by
  obtain ⟨n,hb⟩ := (𝓝 (0 : ℝ)).exists_antitone_basis
  have basis := hb.toHasBasis
  let P (k : ℕ) (i) (w : Dispatch S X s × D.Local × E.Local) :=
    swatch S X s i (w.1 i) ∧
    (D.r i).Shadow (w.1 i) (fun j => w.2.1 ⟨i,j⟩) ∧
    (E.r i).Shadow (w.1 i) (fun j => w.2.2 ⟨i,j⟩) ∧
    (∀ᶠ j in (D.r i).U.f, gap (D.P.sale d ⟨i,j⟩) (w.2.1 ⟨i,j⟩) /
      (D.site U).fee ⟨i,j⟩ ∈ n k) ∧
    (∀ᶠ j in (E.r i).U.f, gap (w.2.2 ⟨i,j⟩) (E.P.sale d' ⟨i,j⟩) /
      (E.site U).fee ⟨i,j⟩ ∈ n k)
  have : Nonempty (Dispatch S X s × D.Local × E.Local) := ⟨⊥⟩
  obtain ⟨w,hw⟩ := Across.saturate P (h.mono (by
    rintro V ⟨x,z,z',sw,t,t',g,g'⟩
    refine ⟨fun _ => (x,z,z'), fun k => ?_⟩
    exact sw.and (t.and (t'.and ((V.eventually_bind.mp (basis.tendsto_right_iff.mp g k trivial)).and
      (V.eventually_bind.mp (basis.tendsto_right_iff.mp g' k trivial)))))))
  exact ⟨fun i => (w i).1 i, fun j => (w j.1).2.1 j, fun j => (w j.1).2.2 j,
    (hw 0).mono fun _ h => h.1, (hw 0).mono fun _ h => h.2.1, (hw 0).mono fun _ h => h.2.2.1,
    basis.tendsto_right_iff.mpr fun k _ => U.eventually_bind.mpr ((hw k).mono fun _ h => h.2.2.2.1),
    basis.tendsto_right_iff.mpr fun k _ => U.eventually_bind.mpr ((hw k).mono fun _ h => h.2.2.2.2)⟩

omit [VelocityKit] [Serre.Available] in
private lemma during_avg (D : Diary o b X s) {J} {L : UFrame J} {e : J → UFrame I}
    (h : Averages L e U) :
    Averages L (fun j => D.during (e j)) (D.during U) := by
  intro p
  exact (U.eventually_bind.trans h).trans
    (eventually_congr (Eventually.of_forall fun j => (e j).eventually_bind.symm))

lemma Hour.bridge [U.CI] (h : Hour D E U d d')
    (hw : D.r.Works U) (hw' : E.r.Works U)
    (d₁ : d.Valid (D.during U)) (d₂ : d'.Valid (E.during U)) :
    Bridge D E U d d' := by
  obtain ⟨_,_,_,avg,a⟩ := h
  refine Bridge.of_across (Across.of avg ?_)
  filter_upwards [a, avg.mp hw, avg.mp hw',
    Averages.valid (during_avg D avg) d₁, Averages.valid (during_avg E avg) d₂] with i hi h₁ h₂ v₁ v₂
  obtain ⟨_,_,_,r,s,x,y⟩ := hi
  exact Bridge.epoch r s h₁ h₂ v₁ v₂ x y

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
