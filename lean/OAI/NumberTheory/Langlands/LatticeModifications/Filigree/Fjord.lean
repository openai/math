module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Compass
import OAI.NumberTheory.Langlands.LatticeModifications.Mooring

/-!
Bills at each depth, displacement bounds through mint price transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {w : Dose o l} {g : Rise l Unit} {j : ℕ}
  {a : District g} {L y D : ℝ}

open scoped _root_.Topology

/-- A fee chart for one depth. -/
structure Bill (a : District g) where
  P : Province l
  D : ℝ
  e : P.O.Fee
  dp : 0 < D
  range : ∀ s, e s ∈ Set.Icc 0 D
  reads (x : (peak g).Pair) : e (P.site _ x) = a.toll D x

abbrev Dose.home (w : Dose o l) := w.r.Home w.U w.A
abbrev Dose.Sky (w : Dose o l) := w.U.Sky w.Pose
abbrev Dose.View (w : Dose o l) := Σ i, w.Pose i

namespace Trip

variable (t : Trip w g j) (e : Bill a)

def face (_ : Trip w g j) (e : Bill a) :=
  e.P.claim w.r w.U w.A j e.e

def delta (y : ℝ) : t.Pic :=
  t.color.env w.home (fun x => y * t.face e x)

abbrev toll (_ : Trip w g j) (e : Bill a) (z : w.View) := e.e (e.P.loc j z.2)

omit [Serre.Available] in
lemma tc (x : w.Sky) :
    Tendsto (t.toll e) x.f (𝓝 (t.face e x)) :=
  Province.tendsto_claim e.range ..

omit [Serre.Available] in
lemma face_bounds (x : w.Sky) : t.face e x ∈ Set.Icc 0 e.D :=
  isClosed_Icc.mem_of_tendsto (t.tc e x) (Eventually.of_forall fun _ => e.range _)

lemma delta_eq (y : ℝ) :
    t.delta e y = KH.displacement e.P j t.valid t.v (y • e.e) := by
  change t.color.env w.home _ = t.color.env w.home _
  apply congrArg
  funext x
  exact ((t.tc e x).const_mul y).limUnder_eq.symm

omit [Serre.Available] in
lemma continuous_face : Continuous (t.face e) := by
  let h : w.View → Set.Icc 0 e.D := fun z => ⟨t.toll e z,e.range _⟩
  have eq : t.face e = fun x => (x.read h).1 :=
    funext fun x => tendsto_nhds_unique (t.tc e x) ((continuous_subtype_val.tendsto _).comp (x.tendsto_read h))
  rw [eq]
  exact (UFrame.Sky.continuous_read h).subtype_val

omit [Serre.Available] in
lemma soft (hy : 0 ≤ y) : Soft w.home (fun x => y * t.face e x) := by
  refine ⟨⟨y*e.D,fun x _ => mul_le_mul_of_nonneg_left (t.face_bounds e x).2 hy⟩,fun c _ => ?_⟩
  have h : IsOpen w.home := isOpen_iUnion fun _ => (w.U.isClopen_sees _).isOpen
  exact h.inter (isOpen_lt continuous_const (continuous_const.mul (t.continuous_face e)))

omit [VelocityKit] [Serre.Available] in
private lemma reads_cast {q : l.Quake} (h : q = peak g) (x : q.Pair) :
    e.e (e.P.site _ x) = a.toll e.D (castPair h x) := by
  subst h; exact e.reads _

omit [Serre.Available] in
lemma toll_eq (x : w.View) (pin : Pinned g (w.T x.1) j) :
    t.toll e x = a.toll e.D (t.look pin x.2) := by
  unfold toll Province.loc
  rw [dite_eq_left t.slot]
  exact reads_cast e pin _

end Trip

/-- Toll monotonicity on strictly positive depths. -/
abbrev Increasing (a : District g) := MonotoneOn a.toll (Set.Ioi 0)

omit [VelocityKit] [Serre.Available] in
lemma increasing {M} {s : Coffer g M} (h : a.Cut s) : Increasing a :=
  fun _ hx _ _ => h.mono hx

namespace Trip
variable {t : Trip w g j} {e : Bill a}

omit [Serre.Available] in
lemma face_mono (h : Increasing a) {e' : Bill a} (le : e.D ≤ e'.D) :
    t.face e ≤ t.face e' := by
  intro x
  apply le_of_tendsto_of_tendsto (t.tc e x) (t.tc e' x)
  filter_upwards [x.tendsto.eventually t.pins] with z hz
  rw [t.toll_eq e z hz,t.toll_eq e' z hz]
  exact h e.dp e'.dp le _

omit [Serre.Available] in
lemma jar_seen (h : Increasing a) (le : e.D ≤ D)
    {x : w.Sky} (mem : x ∈ w.home) {b} (lt : b < t.face e x) :
    x ∈ w.U.sees (t.jar a D b) := by
  obtain ⟨n,quay⟩ := Set.mem_iUnion.mp mem
  change ∀ᶠ z in x.f, w.r.Quay w.A n z.1 z.2 at quay
  change ∀ᶠ z in x.f, z ∈ t.jar a D b
  filter_upwards [quay, x.tendsto.eventually t.pins, (t.tc e x).eventually (lt_mem_nhds lt)]
    with z sea pin high
  change b < t.toll e z at high
  rw [t.toll_eq e z pin] at high
  exact ⟨sea.1.inside,pin,high.trans_le (h e.dp (e.dp.trans_le le) le _)⟩

def Forms (t : Trip w g j) (e : Bill a) (y : ℝ) :=
  t.color.Forms (t.delta e y) w.home (fun x => y * t.face e x)

lemma Scaled.forms [w.U.CI] {A : t.Pic} (sc : t.Scaled a D y A)
    (h : Increasing a) (le : e.D ≤ D) (hy : 0 ≤ y) :
    t.Forms e y ∧ t.delta e y ≤ A := by
  have pay : t.color.Covers A w.home (fun x => y * t.face e x) := by
    intro x home
    refine t.color.close' fun d lt => ?_
    by_cases dp : 0 < d
    · have pos : 0 < y :=
        pos_of_mul_pos_left (dp.trans lt) (t.face_bounds e x).1
      change d < y * t.face e x at lt
      rw [mul_comm, ← div_lt_iff₀ pos] at lt
      have r := sc (d/y) ⟨div_pos dp pos,
        lt.trans_le ((t.face_bounds e x).2.trans le)⟩ x (jar_seen h le home lt)
      rwa [mul_div_cancel₀ _ pos.ne'] at r
    · exact t.color.down' (t.color.zero' A x) (not_lt.mp dp)
  have form := OrderSheet.forms_of_covers (t.soft e hy) pay
  exact ⟨form,form.le pay⟩

/-- Earned and moored. -/
structure Moor (t : Trip w g j) (a : District g) (s : Sprig g) : Prop where
  earn : Earns a.toll s
  home {d} : 0 < d → (w.job s j).sky t.v d ⊆ w.home

omit [Serre.Available] in
lemma moor {s : Sprig g} (earn : Earns a.toll s) {d f q}
    (m : Morning d w.U w.T f (s.fleck w.T j) q) :
    t.Moor a s := by
  refine ⟨earn,?_⟩
  intro D hp
  obtain ⟨-,-,ord,native,_,_,_,light,-⟩ := m
  obtain ⟨n,h⟩ := w.r.quay_spot light native ord hp t.slots
  intro x seen
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  change ∀ᶠ z in x.f, w.r.Quay w.A n z.1 z.2
  change ∀ᶠ z in x.f, z ∈ (w.job s j).field t.v D at seen
  filter_upwards [seen,x.tendsto.eventually h] with z yes valid
  change z.2 ∈ w.r.spot w.A (s.fleck w.T j) z.1 (t.v.width z.1 * D) at yes
  rw [t.width_one,one_mul] at yes
  exact valid _ yes

variable {s : Sprig g} {d : ℝ}

omit [Serre.Available] in
lemma Moor.shores (ms : t.Moor a s)
    (h : Increasing a) (hd : d ∈ Set.Ioc 0 e.D)
    {x} (hx : x ∈ (w.job s j).sky t.v d) :
    x ∈ w.home ∧ d ≤ t.face e x := by
  refine ⟨ms.home hd.1 hx, le_of_tendsto_of_tendsto tendsto_const_nhds (t.tc e x) ?_⟩
  change ∀ᶠ z in x.f, z ∈ (w.job s j).field t.v d at hx
  filter_upwards [hx,x.tendsto.eventually t.pins] with z yes pin
  rw [t.toll_eq e z pin]
  exact (ms.earn d hd.1 _ ((t.spot pin s d z.2).mp yes).1).trans
    (h hd.1 e.dp hd.2 _)

def crate (t : Trip w g j) (s : Sprig g) (d y : ℝ) :=
  (w.job s j).box t.valid t.v d y

abbrev Crated (t : Trip w g j) (s : Sprig g) (d y : ℝ) :=
  (w.job s j).HasBox t.valid t.v d y

lemma spiced_iff {A : t.Pic} (hs : t.Crated s d y) :
    t.Spiced s d (y*d) A ↔ t.crate s d y ≤ A :=
  Surface.Forms.le_iff hs |>.symm

lemma Forms.above (f : t.Forms e y) (hy : 0 ≤ y) (h : Increasing a)
    (ms : t.Moor a s) (hd : d ∈ Set.Ioc 0 e.D)
    (hs : t.Crated s d y) :
    t.crate s d y ≤ t.delta e y := by
  refine (spiced_iff hs).mp fun x hx => ?_
  obtain ⟨home,paid⟩ := ms.shores h hd hx
  exact (Surface.Forms.covers f x home).down (mul_le_mul_of_nonneg_left paid hy)

lemma Forms.rebate (f : t.Forms e y) (hy : 0 ≤ y) (h : Increasing a)
    (ms : t.Moor a s) (hd : d ∈ Set.Ioc 0 e.D) {r} (r0 : 0 ≤ r) :
    t.Spiced s d (y*d-r) (lower r (t.delta e y)) := by
  intro x hx
  obtain ⟨home,paid⟩ := ms.shores h hd hx
  exact ((Surface.Forms.lower f r0).covers x home).down
    (sub_le_sub (mul_le_mul_of_nonneg_left paid hy) le_rfl)

end Trip

variable {M : Type} {s : Coffer g M}

structure Sounding (t : Trip w g j) (a : District g) (s : Coffer g M) (L : ℝ) :
    Prop extends t.Boreal L where
  cut : a.Cut s
  moor (m) : t.Moor a (s.mint m)
  crated (m) {d y} : 0 < d → 0 < y → t.Crated (s.mint m) d y

variable {t : Trip w g j} [w.U.CI] {b : ℝ}

lemma Compass.forms {R d} (c : Compass a s L y b 0 D R d)
    (f : Sounding t a s L) (e : Bill a) (le : e.D ≤ D) (hy : 0 ≤ y) (hb : 0 < b)
    (A : t.Pic) (outlay : ∀ m ∈ R, t.crate (s.mint m) d b ≤ A) :
    t.Forms e y ∧ t.delta e y ≤ A := by
  apply Trip.Scaled.forms _ (increasing f.cut) le hy
  apply c.scans f.toBoreal
  intro m hm
  rw [add_zero,zero_mul,sub_zero]
  exact (Trip.spiced_iff (f.crated m c.depth.1 hb)).mpr (outlay m hm)

variable [BeaconAPI.{0}] [Wall.MatchAPI]

namespace Sounding
variable (h : Sounding t a s L)
include h

lemma forms (e : Bill a) (hy : 0 ≤ y) : t.Forms e y := by
  obtain ⟨b,gt⟩ := exists_gt y
  obtain ⟨D,le,R,d,c⟩ := ((eventually_ge_atTop e.D).and
    (compass h.cut hy gt le_rfl L (T := 0))).exists
  exact (c.forms h e le hy (hy.trans_lt gt)
    (R.sup fun m => t.crate (s.mint m) d b) (fun _ hm => Finset.le_sup (f := fun m => t.crate (s.mint m) d b) hm)).1

lemma mono {e e' : Bill a} (le : e.D ≤ e'.D) (hy : 0 ≤ y) (yb : y ≤ b) :
    t.delta e y ≤ t.delta e' b :=
  Surface.Forms.mono (h.forms _ hy) (h.forms _ (hy.trans yb)) fun x _ =>
    mul_le_mul yb (Trip.face_mono (increasing h.cut) le x)
      (t.face_bounds e x).1 (hy.trans yb)

lemma down (e : Bill a) (hy : 0 ≤ y) {r : ℝ} (r0 : 0 ≤ r) :
    lower (r * e.D) (t.delta e (y+r)) ≤ t.delta e y := by
  apply (Surface.Forms.lower (h.forms _ (add_nonneg hy r0))
    (mul_nonneg r0 e.dp.le)).mono (h.forms _ hy)
  intro x _
  linarith [mul_le_mul_of_nonneg_left (t.face_bounds e x).2 r0]

lemma up (hy : 0 ≤ y) (lt : y < b) {r : ℝ} (r0 : 0 ≤ r) :
    ∀ᶠ D in atTop, ∀ e : Bill a, e.D = D →
      t.delta e y ≤ lower (r*e.D) (t.delta e (b+r)) := by
  filter_upwards [compass h.cut hy lt r0 L] with D wit e eq
  subst D
  obtain ⟨R,d,c⟩ := wit
  have hi := add_nonneg (hy.trans lt.le) r0
  have sc := c.scans h.toBoreal _ (fun m _ => (h.forms e hi).rebate hi
    (increasing h.cut) (h.moor m) c.depth (mul_nonneg r0 e.dp.le))
  exact (sc.forms (increasing h.cut) le_rfl hy).2

end Sounding

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
