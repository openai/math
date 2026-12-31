module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Arctic
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Clinic
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Beacon.BeaconGale
public import OAI.NumberTheory.Langlands.LatticeModifications.Soaked

/-!
Sweeping prices across a single peak (ordinary geometry).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {w : Dose o l} {g : Rise l Unit} {j : ℕ}

structure Trip (w : Dose o l) (g : Rise l Unit) (j : ℕ) where
  valid : w.cap.Valid w.U
  v : Viewport w.U
  width : v.width = 1
  slots : w.A.slots = {j}
  pins : ∀ᶠ i in w.U.f, Pinned g (w.T i) j

namespace Dose

abbrev r (w : Dose o l) := Terrain.land w.T w.t w.z
abbrev Pose (w : Dose o l) := w.r.poses w.A
abbrev Inside (w : Dose o l) {i} (x : w.Pose i) :=
  x.Inside w.r.x (w.r.micro i) w.A

abbrev job (w : Dose o l) (s : Sprig g) (j) :=
  w.lease (s.fleck w.T j)

end Dose

namespace Trip

variable (t : Trip w g j)

abbrev sheet := (w.cap.book t.valid t.v).book
abbrev color := t.sheet.surface
abbrev Pic := (w.cap.sound t.v).Pic (w.cap.bus t.v)

omit [Serre.Available]

lemma width_one (i) : t.v.width i = 1 := congrFun t.width i

include t in
lemma slot : j ∈ w.A.slots := by rw [t.slots]; exact Finset.mem_singleton_self _

include t in
lemma subslots : Subsingleton (↥(w.A.slots)) := by rw [t.slots]; infer_instance

abbrev key : w.A.slots := ⟨j, t.slot⟩

def look {i} (h : Pinned g (w.T i) j) (x : w.Pose i) : (peak g).Pair :=
  castPair h (x.pair t.key)

def jar (a : District g) (D τ : ℝ) : Set (Σ i, w.Pose i) :=
  {x | w.Inside x.2 ∧ ∃ h, τ < a.toll D (t.look h x.2)}

def Scaled (a : District g) (D y : ℝ) (A : t.Pic) : Prop :=
  ∀ τ ∈ Set.Ioo 0 D, t.color.Covers A (w.U.sees (t.jar a D τ)) (fun _ => y * τ)

def Spiced (s : Sprig g) (d b : ℝ) (A : t.Pic) : Prop :=
  t.color.Covers A ((w.job s j).sky t.v d) (fun _ => b)

lemma spot {i} (h : Pinned g (w.T i) j) (s : Sprig g) (d : ℝ) (x : w.Pose i) :
    ⟨i,x⟩ ∈ (w.job s j).field t.v d ↔ t.look h x ∈ s.spot d ∧ w.Inside x := by
  change x ∈ w.r.spot w.A (s.fleck w.T j) i (t.v.width i * d) ↔ _
  rw [t.width_one,one_mul]
  apply and_congr_left'
  exact ⟨fun ⟨_,p⟩ => (zone_iff h ..).mp p, fun p => ⟨t.slot,(zone_iff h ..).mpr p⟩⟩

omit [VelocityKit] in
private lemma castPair_window {q q' : l.Quake} (h : q = q') (x : q.Pair) (e : l.Window) :
    castPair h (x.window e) = (castPair h x).window e := by subst h; rfl

lemma look_reframe {i} (h : Pinned g (w.T i) j) (x : w.Pose i) (e : l.Window) :
    t.look h (x.reframe e) = (t.look h x).window e :=
  castPair_window h ..

lemma ray_eq (H : ℝ) (q : w.cap.Dials t.v) (x y : w.Pose q.1)
    (h : w.cap.cut q.1 x = w.cap.cut q.1 y) :
    w.cap.ray t.v H q x = w.cap.ray t.v H q y := by
  unfold Capsule.ray Capsule.scan Capsule.rainCost
  rw [h]

end Trip

abbrev Dose.votes (w : Dose o l) := w.r.votes w.A ⊤

structure Trip.Boreal (_ : Trip w g j) (L : ℝ) : Prop where
  ord : g.Ordinary
  prismatic : w.r.Prismatic w.U w.A w.cap
  gale : w.r.Gales w.U w.A ⊤ w.cap
  level : Gale.level w.votes < L

/-- Finite stencils with sweeping scale. -/
structure Rose {M : Type} (s : Coffer g M) (a : District g) (V : Set M)
    (L D δ : ℝ) : Prop where
  lights : ∃ N, ∀ x, ∀ τ ∈ Set.Ioo 0 (a.toll D x),
    ∃ e : l.Window, e.1 = 1 ∧ s.gem.Beam N (x.window e) D τ V L δ

variable {t : Trip w g j} {L D y δ : ℝ}
  {M : Type} {s : Coffer g M} {a : District g}

private lemma Trip.Boreal.mirror (h : t.Boreal L)
    {A : t.Pic} {H V} (be : w.cap.Beacon t.v t.valid A H V) :
    ∀ᶠ q in V.f, ∀ (x : w.Pose q.1) (e : l.Window), e.1 = 1 →
      w.cap.ray t.v H q (x.reframe e) = w.cap.ray t.v H q x := by
  apply be.follows
  intro _ _
  filter_upwards [h.prismatic] with i hi
  exact fun _ x e one => t.ray_eq _ _ _ _ (hi x e one)

omit [VelocityKit] [Serre.Available] in
private lemma inside_of_offset {i : w.I} (x z : w.Pose i)
    (e : x.offset = z.offset) (h : w.Inside z) : w.Inside x := by
  intro b hb
  rw [e]
  exact h b hb

variable [BeaconAPI.{0}] [Wall.MatchAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma Rose.scaled [w.U.CI] {V : Set M} (rose : Rose s a V L D δ)
    (fin : V.Finite) (h : t.Boreal L) (dp : 0 < D)
    (cap : y ∈ Set.Icc 0 L) (u : Lift)
    (A : t.Pic) (b : ℝ) (margin : (y+δ)*D < b)
    (warm : ∀ m ∈ V, t.Spiced (s.mint (m,u)) (D / slack u) b A) :
    t.Scaled a D y A := by
  intro τ bounds
  by_contra miss
  obtain ⟨N,light⟩ := rose.lights
  obtain ⟨H,Hp,Hb,Hτ⟩ : ∃ H : ℝ, 0 < H ∧ b ≤ H ∧ y*τ ≤ H :=
    ⟨max (max b (y*τ)) 1, by simp, by simp, by simp⟩
  obtain ⟨U,be⟩ := BeaconAPI.exists_beacon w.cap t.v t.valid A H Hp
  obtain ⟨cut,lt,frost⟩ := be.fails miss Hτ
  obtain ⟨ε,ep,small⟩ := exists_between (lt_min
    (sub_pos.mpr h.level) (div_pos (sub_pos.mpr lt) (mul_pos (by norm_num : (0:ℝ)<2) Hp)))
  have spice := lt_min_iff.mp small
  have tilt : Gale.level w.votes + ε ≤ L := by linarith [spice.1]
  have low : cut + 2*(ε*H) < y*τ := by
    linarith [(lt_div_iff₀ (show 0 < 2*H by positivity)).mp spice.2]
  have hot := (eventually_all_finite fin).mpr fun m hm => be.high (warm m hm) Hb margin
  obtain ⟨q,mirror,rng,air,high,x,xjar,xice⟩ := ((h.mirror be).and
    ((be.range Hp.le).and ((be.forecast Hp h.gale N ε ep 1).and
      (hot.and frost)))).exists
  obtain ⟨xi,pin,toll⟩ := xjar
  obtain ⟨e,one,beam⟩ := light _ _ ⟨bounds.1,toll⟩
  rw [← t.look_reframe] at beam
  simp only [t.width_one, one_mul] at xice air
  obtain ⟨sky⟩ := air H ⟨Hp.le, le_rfl⟩
  suffices y*τ ≤ w.cap.ray t.v H q (x.reframe e) + 2*(ε*H) by
    rw [mirror x e one] at this
    exact (not_lt.mpr this) ((add_lt_add_left xice _).trans low)
  have := t.subslots
  refine Gem.Beam.weather t.key pin _ h.ord beam sky Hp tilt cap
    (fun z => (rng z).1) ?_ ?_
  · intro z tier off
    exact Station.Allows.mark ⟨tier,inside_of_offset z x off xi⟩
  · intro m hm z _ off label ball
    have hotz := high m hm z
    rw [t.width_one,one_mul] at hotz
    apply hotz
    refine (t.spot pin _ _ z).mpr ⟨s.outer (m,u) _ dp ?_ ball,
      inside_of_offset z x off xi⟩
    rwa [Trip.look,castPair_label]

/-- Uniform receipt for depths above a threshold. -/
structure Compass (a : District g) (s : Coffer g M) (L y b T D : ℝ)
    (R : Finset (M × Lift)) (d : ℝ) : Prop where
  depth : d ∈ Set.Ioc 0 D
  scans {w : Dose o l} {j} {t : Trip w g j} [w.U.CI] :
    t.Boreal L → ∀ A,
      (∀ m ∈ R, t.Spiced (s.mint m) d ((b+T)*d - T*D) A) →
      t.Scaled a D y A

omit [Serre.Available] [BeaconAPI] [Wall.MatchAPI] in
lemma Trip.Boreal.mono (h : t.Boreal L) {B : ℝ} (le : L ≤ B) : t.Boreal B :=
  { h with level := h.level.trans_le le }

theorem compass (cut : a.Cut s) {b T : ℝ} (y0 : 0 ≤ y) (lt : y < b)
    (T0 : 0 ≤ T) (L : ℝ) :
    ∀ᶠ D in atTop, ∃ R d, Compass a s L y b T D R d := by
  classical
  obtain ⟨c,yc,cb⟩ := exists_between lt
  have cp : 0 < c + T := by linarith
  obtain ⟨μ,hμ,μ'⟩ := exists_between
    (show 1 < (b+T) / (c+T) by rw [lt_div_iff₀ cp]; linarith)
  obtain ⟨u,hu⟩ := slim_lift hμ
  have slack_lt := (lt_div_iff₀ cp).mp (hu.trans_lt μ')
  have sp : 0 < slack u := zero_lt_one.trans (one_lt_slack _)
  have clt : c + T < (b+T) / slack u := (lt_div_iff₀ sp).mpr (by rwa [mul_comm])
  obtain ⟨B,high⟩ := exists_gt (max L y)
  obtain ⟨lB,yB⟩ := max_lt_iff.mp high
  obtain ⟨V,fin,H,Hpos,shines⟩ := cut.sweep (y0.trans_lt yB) (sub_pos.mpr yc)
  filter_upwards [eventually_ge_atTop H] with D ge
  have rose : Rose s a V B D (c-y) := ⟨shines D ge⟩
  have dp := Hpos.trans_le ge
  have margin : (y+(c-y))*D < (b+T)*(D / slack u)-T*D := by
    rw [lt_sub_iff_add_lt, ← add_mul, show y + (c-y) = c by ring,
      mul_div_left_comm, mul_comm D]
    exact mul_lt_mul_of_pos_right clt dp
  refine ⟨fin.toFinset.image (fun m => (m,u)), D / slack u,
    ⟨div_pos dp sp, div_le_self dp.le (one_lt_slack _).le⟩,?_⟩
  intro w j t _ h A hits
  exact rose.scaled fin (h.mono lB.le) dp ⟨y0,yB.le⟩ u A _ margin
    (fun m hm => hits _ (Finset.mem_image_of_mem _ (fin.mem_toFinset.mpr hm)))

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
