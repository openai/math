module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Ballad
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.EchoTape

/-!
# Reception of a wallet

Each paid cut tunes exactly (no haze) to its image on the outer
aerial. This uses price economy and the short-window receipt.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands

open Mirror Filter Hum
open scoped Ac ENNReal
open Custodian (Books Wallet Register)

variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g} {M : Type*}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {r : Station I l y} {v : Viewport U}

variable {O : BoxOffice C r v} {W : Wallet U g M b}
  {Z : Finset ℕ} {ok : Badges → Prop} {pic : O.Still M}
namespace Transmitter

variable (t : Transmitter O W Z ok pic)
  {A : Badges} {J : Type} (V : UFrame J)

local notation "ρ" => V.prodSnd U

abbrev radio (a : ok A) : Tone.Radio (dub ρ t.clef) (v.outer V) (dub ρ (b.v A))
    ((O.aerial A).outer V) where
  B := dub ρ (W A).amb
  tuner := dub ρ (t.tuner A a)
  q := dub ρ (W A).send
  split := (ρ).tendsto.eventually (t.split A a)
  fits := (ρ).tendsto.eventually t.fits

variable (a : ok A)
local notation "R" => t.radio V a

lemma meter_eq : dub ρ (W A).money.unit =ᶠ[(V.prod U).f] (R).meter := by
  filter_upwards [(ρ).tendsto.eventually (t.meter A a)] with j hj
  change (W A).money.unit j.2 = v.width j.2 * _
  rw [t.width, one_mul]
  exact hj

lemma edge_radio {X : Wire g} (D E : Cut X) :
    edge (V.prod U) (R).meter (dub ρ D) (dub ρ E) = edge U (W A).money.unit D E :=
  (gain_meter _ (t.meter_eq V a).symm).trans (dub_edge ρ _ D E)

lemma heard_le {D E : Cut (W A).amb} (h : (W A).crate.Below D E) :
    (R).heard (dub ρ E) ≤ (R).heard (dub ρ D) := by
  rw [← (elen_faithful _).eGap_eq_zero, Tone.Radio.cost_heard, edge_radio]
  exact ambient_edge h

lemma signal_le {D E : Cut (b.v A)} (h : edge U (W A).money.unit D E = 0) :
    (R).signal (dub ρ E) ≤ (R).signal (dub ρ D) :=
  ((R).signal_le_iff ..).mpr ((t.edge_radio V a D E).trans h)

section
variable [∀ i, Subsingleton (Eval (C i))]

lemma tune {f} (hf : (W A).crate.Room f) {D} (h : (W A).Full f D) :
    (R).signal (dub ρ D) = (R).watt.play _ (Aerial.constantAlbum V (pic A f)).cover.val := by
  obtain ⟨E,B,hE,shows,spec⟩ := t.receipt A a hf
  change (R).heard (dub ρ ((W A).pre D)) = _
  have eq : (R).heard (dub ρ ((W A).pre D)) = (R).heard (dub ρ E) :=
    le_antisymm (t.heard_le V a (Epic.Crate.Full.spans h _ hE.pays))
      (t.heard_le V a (hE.spans _ h.pay))
  let b' i := (slit (O.aerial A) v g i).push (B i)
  rw [eq, ← ((Aerial.constantAlbum V (pic A f)).shows (fun _ => b')
    (.of_forall fun _ => shows)).val]
  have hi : ∀ ji : J × I, ∀ h : (g ji.2).c.W ≤ (v.outer V).W ji,
      dub ρ b' ji = (up _ h).push (B ji.2) := by
    intro ji hi
    change (slit (O.aerial A) v g ji.2).push _ = _
    rw [slit, dite_eq_left (show (g ji.2).c.W ≤ v.W ji.2 from hi)]
    rfl
  refine Eq.trans ?_ ((R).play_up (dub ρ B) (dub ρ b') (.of_forall hi)).symm
  apply Sound.sub_congr
  filter_upwards [(ρ).tendsto.eventually spec] with j hj
  exact congrArg ((R).big j) hj.symm

variable {f f' : M → ℝ} {h : ℝ}

include t a in
lemma span (x : Loop (W A) f f' h) :
    (Aerial.constantAlbum V (pic A f)).cover ≤ (Aerial.constantAlbum V (pic A f')).cover := by
  obtain ⟨_,hf⟩ := t.fiscal A a
  apply ((R).watt.play_le (v.outer V) ..).mp
  rw [← t.tune V a x.room x.top, ← t.tune V a x.room' x.bot]
  exact t.signal_le V a (x.back hf)

include t a in
lemma low (x : Loop (W A) f f' h) (hh : 0 ≤ h) :
    lower h (Aerial.constantAlbum V (pic A f')).cover ≤ (Aerial.constantAlbum V (pic A f)).cover := by
  obtain ⟨_,hf⟩ := t.fiscal A a
  have se : ((R).target.shutter (v.outer V)).op h = (R).step (fun _ => h) := by
    unfold Tone.Radio.step
    apply congrArg ((R).target.sound (v.outer V)).map
    funext ji
    exact congrArg (tau · _) (show v.width ji.2 * h = h by rw [t.width, one_mul])
  apply ((R).watt.record_le (v.outer V) ..).mp
  rw [Aerial.Watt.record_lower]
  change (((R).target.shutter (v.outer V)).op h).push ((R).watt.play _ _) ≤ (R).watt.play _ _
  rw [← t.tune V a x.room x.top, ← t.tune V a x.room' x.bot, se, ← Tone.Radio.signal_back]
  exact t.signal_le V a (E := delay h x.base) (delay_above hf (t.scale A a) x.top.pay x.bot x.room.1 hh x.step)

end

variable {X Y : Badges} (c : ok X) (d : ok Y) (e : CatWords X Y A)

lemma sync : ∃ feeds,
    (t.radio V c).Matches (t.radio V d) (R) (dub ρ (b.mul X Y A)) ((O.split e).outer V) feeds := by
  obtain ⟨g,h,φ,hφ⟩ := t.link c d a e
  refine ⟨⟨dub ρ φ⟩, ?_⟩
  filter_upwards [(ρ).tendsto.eventually (h.square.and hφ)] with j hj
  exact ⟨g (ρ j), hj.1.symm, hj.2⟩

include t c d a e in
lemma pays {f f' h} {g g' p p'} (x : Loop (W X) g g' h) (y : Loop (W Y) p p' h) (z : Loop (W A) f f' h)
    (he : g + p = f) :
    edge U (W A).money.unit (blast (b.mul X Y A) x.cap y.cap) z.cap = 0 := by
  obtain ⟨_,link,_⟩ := t.link c d a e
  obtain ⟨_,hx⟩ := t.fiscal X c
  obtain ⟨_,hy⟩ := t.fiscal Y d
  obtain ⟨_,hz⟩ := t.fiscal A a
  apply obsolete hz z.top
  refine link.pays hx hy hz x.room.1 y.room.1 z.room ?_ x.top.pay y.top.pay
  rintro i j k ⟨rfl,rfl⟩
  rw [← he]; exact le_rfl

end Transmitter


structure Role (W : Wallet U g M b) (act : M → ℝ) (q : Cue M) (h : ℝ) where
  A : Badges
  fee : M → ℝ
  radius : ℝ
  plays : q.plays A fee radius
  cash : ℝ
  nonneg : 0 ≤ cash
  limit (i) : fee i ≤ cash
  job : Loop (W A) fee (fee+h • act) h

variable {T : Set Crystal.Tolerance} {act : M → ℝ} {q : Cue M} {h : ℝ}

namespace Role
variable (x y z : Role W act q h)

abbrev sleeve := x.job.sleeve

def prize := (W x.A).crate.value (x.fee+h • act) - (W x.A).crate.value x.fee

structure Mix : Prop where
  cat : CatWords x.A y.A z.A
  fees : x.fee + y.fee = z.fee
  cash : x.cash + y.cash = z.cash

end Role

variable [∀ i, Subsingleton (Eval (C i))]

structure Stage (_ : Transmitter O W Z ok pic)
    (T : Set Crystal.Tolerance) (_ : M → ℝ) (q : Cue M) (h : ℝ) where
  sound : q.Sound ok
  pos : 0 < h
  valid {A} : ok A → O.valid A
  J : Type
  V : UFrame J
  E : Era r.v Z J
  w : ℝ
  budget : w ≤ q.budget
  nonneg : 0 ≤ w
  fair : O.Fair E V w 1 T ok
  site : ∀ j, E.depot.racks j → M


namespace Stage
variable
  {t : Transmitter O W Z ok pic} (s : Stage t T act q h)

local notation "ρ" => s.V.prodSnd U
local notation "d" => Fintype.card (S.Pegboard Z)

variable (x y z : Role W act q h)

include s in
lemma eligible : ok x.A := s.sound.ok_of x.plays

include s in
lemma positive : 0 < x.radius := s.sound.pos x.plays

def Hired : Prop :=
  O.Sings s.E s.V act pic h s.site x.A x.fee x.radius

theorem host (t : Transmitter O W Z ok pic) {times} (g : O.Gig Z T ok act pic q times)
    (hp : 0 < h) (ht : times h) {K : Type} [Finite K] (a : K → Role W act q h) :
    ∃ s : Stage t T act q h, ∀ k, s.Hired (a k) := by
  obtain ⟨J,V,E,w,p,nn,b,⟨f⟩,_,h⟩ := g.book h hp ht K
    (fun k => (a k).A) (fun k => (a k).fee) (fun k => (a k).radius) fun k => (a k).plays
  exact ⟨⟨g.sound,hp,@g.valid,J,V,E,w,b,nn,f,p⟩,h⟩

def table : s.E.depot.Table :=
  ⟨x.cash, x.nonneg, fun j i => x.fee (s.site j i), fun _ _ => x.limit _⟩

variable {x y z}

def song (hx : s.Hired x) : Ballad (dub ρ t.clef) s.E.depot s.V v d h s.w where
  X := dub ρ (b.v x.A)
  s := replay ρ x.sleeve
  A := O.aerial x.A
  radio := t.radio s.V (s.eligible x)
  meter := t.meter_eq ..
  window := s.fair.window _ (s.eligible x)
  density := by rw [s.fair.density, t.sigma _ (s.eligible x)]; simp
  rectangles := O.rectangles s.E 1 x.A (s.valid (s.eligible x))
  welcome := s.fair.welcome ..
  table := s.table x
  hi := Aerial.constantAlbum s.V (pic x.A (x.fee+h • act))
  dust := Aerial.constantAlbum s.V (pic x.A x.fee)
  span := t.span _ (s.eligible x) x.job
  low := t.low _ (s.eligible x) x.job s.pos.le
  cap := t.tune _ _ x.job.room x.job.top
  base := t.tune _ _ x.job.room' x.job.bot
  hears := (hx _ _ (fun _ _ => rfl)).1
  radius := x.radius
  detects := (hx _ _ (fun _ _ => rfl)).2

lemma cost (hx : s.Hired x) : (s.song hx).cost = x.prize := by
  obtain ⟨_,hf⟩ := t.fiscal _ (s.eligible x)
  apply (ENNReal.ofReal_eq_ofReal_iff (gap_nonneg ..) (x.job.gain_nonneg hf)).mp
  change ENNReal.ofReal (s.song hx).cost = _
  rw [← (s.song hx).edge_cost]
  exact (dub_edge (ρ) (W x.A).money.unit x.job.cap x.job.base).trans (x.job.edge hf)

def duet (hx : s.Hired x) (hy : s.Hired y) (hz : s.Hired z) (m : x.Mix y z) :
    Ballad.Duet (s.song hx) (s.song hy) (s.song hz) (dub ρ (b.mul x.A y.A z.A)) where
  send := (O.split m.cat).outer s.V
  pair := s.fair.pair (s.eligible x) (s.eligible y) (s.eligible z) m.cat
  feed := (t.sync s.V (s.eligible z) (s.eligible x) (s.eligible y) m.cat).choose
  sync := (t.sync s.V (s.eligible z) (s.eligible x) (s.eligible y) m.cat).choose_spec
  adds := ⟨m.cash.symm, fun _ _ => congrFun m.fees.symm _⟩
  pays :=
    (dub_edge (ρ) (W z.A).money.unit (blast (b.mul x.A y.A z.A) x.job.cap y.job.cap) z.job.cap).trans
      (t.pays (s.eligible z) (s.eligible x) (s.eligible y) m.cat x.job y.job z.job m.fees)

end Stage

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
