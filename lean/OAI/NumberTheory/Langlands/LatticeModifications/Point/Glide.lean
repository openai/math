module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Skater

/-!
# Far skating

Year when the conditions in `Glide` hold. For an area customer,
either some far bank covers it or there is a diagonal through it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open MGL Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

abbrev Skater.raw (s : Skater S f D m) (t : Tuner) := s.proj.hire.raw t S.chassis

abbrev Skater.cap (_s : Skater S f D m) := Rates.rawCap m

namespace Antenna

open FieldSetup.Scope.Quake
open scoped Classical

variable [GenericKit.{0}] (a : Antenna S B b f t) {i : a.I}
    (h : a.s.Wears D) (c : a.Center i)
    (client : Client b D) (s : Skater S f D (a.s.m D i))

abbrev color (i) := (a.s.T i).colors b

abbrev customer (x : a.s.sites D i) :=
  ((a.read h x).site false).offset (x.offset client.badge)

abbrev residual (x : a.s.sites D i) (g : Offset S.n F) :=
  (a.drift i)⁻¹ * (g * x.offset client.badge)

abbrev lit (g) := ((a.focus c).site false).offset g

variable [VelocityKit.{0}]

abbrev sEcho := a.echo s.proj (s.raw t)
abbrev sEnergy := a.energy s.proj (s.raw t)
abbrev sNet := a.sprig h c s.proj (s.raw t) s.panel

abbrev Drowned (d) (x) :=
  s.panel.shot.Drowns (o := a.ear i) c (s.raw t) s.cap (a.s.m D i).coarse d
    (a.s.u*d) (a.s.music D i x)

variable (A : a.Airspace) (K : Set (Offset S.n F)) (n : ℕ) (L : ℝ)

structure Glide : Prop where
  shift : a.Shift h c s.proj (s.raw t) n K s.cap (a.s.m D i).coarse
  sound : s.Sound client t K L
  color_mem : a.color i ∈ A.colors
  residual_mem : ∀ {d x g}, a.Admitted h c d x g → a.residual client x g ∈ K
  loss_large : 4 ≤ s.rink.loss
  loss_far : 8*(a.s.u+1) ≤ A.θ / Real.exp 1 * s.rink.loss
  pos : 0 < s.rink.r

namespace Glide

variable {a h c client s A K n L} (z : a.Glide h c client s A K n L)
include z

lemma tone (k) (j : s.proj.g.Part (some k)) :
    a.tone s.proj j = a.color i := by rw [Antenna.tone, z.sound.col]

lemma fee_loss :
    s.rink.loss / 2 ≤ s.rink.loss - 2/s.cap^10 := by
  have : 2 / s.cap^10 ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ z.shift.cap)
  linarith [z.loss_large]

lemma through [HaveKinematics] {d x g} (hx : a.Admitted h c d x g)
    (y) {w} (hw : w⁻¹ * a.residual client x g ∈ S.chart.cube s.rink.r) :
    Contacts S s.proj.g (some (s.left y)) (a.film s.proj x)
      (a.lampFilm h c s.proj w) (A.θ / Real.exp 1 * d) (fun _ => 4*s.rink.r) := by
  intro j
  have ho := A.ordered _ (show a.tone s.proj j ∈ A.colors by
    rw [z.tone _ j]
    exact z.color_mem)
  have hθ := A.pos
  have hd := hx.pos
  refine ⟨_, ?_, a.see h s.proj hx w j ho (by positivity) ?_⟩
  · rw [z.sound.badge _ j,mul_inv_rev,mul_assoc]
    exact S.chart.cube_mono (show s.rink.r ≤ 4*s.rink.r by linarith [z.pos]) hw
  intro p
  have hr : Real.exp (s.proj.hire.recut j) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    change (s.proj.hire.row j).2.2.val ≤ _
    rw [(s.layout_left y).row]
    exact (z.sound.far.recut _).2
  have hs : 0 < S.clock.speed (a.dial s.proj j).color p := inv_pos.mpr (Real.exp_pos _)
  calc
    _ ≤ A.θ / Real.exp 1 * d * Real.exp 1 * S.clock.speed (a.dial s.proj j).color p := by gcongr
    _ = A.θ * S.clock.speed (a.dial s.proj j).color p * d := by
      field_simp
    _ ≤ _ := by
      gcongr
      rw [dial,z.tone _ j]
      exact A.speed _ z.color_mem _ _

lemma customer_ready {d x g} (hx : a.Admitted h c d x g) (k) :
    ReadyFilm S s.proj.g (some k) (a.film s.proj x) (a.s.m D i).coarse :=
  fun j => (z.shift.test x (z.shift.reach.crowd d hx.pos _ hx.crowd)).2 j

lemma dichotomy [HaveKinematics] {d x g} (hx : a.Admitted h c d x g) :
    a.Drowned c s d x ∨ ∃ p ∈ s.diag, ∃ w, w⁻¹ * p ∈ S.chart.cube (20*(a.s.m D i).coldSide) ∧
      w⁻¹ * a.residual client x g ∈ S.chart.cube s.rink.r := by
  obtain ⟨y,w,hw,hr⟩ := z.sound.far.cover _ (z.residual_mem hx)
  by_cases hfar : s.Far w
  · left
    have hθ := A.pos
    have hd := hx.pos
    have ht : w ∈ s.panel.tiles (s.left y) := by
      rw [s.tiles_left]
      exact Finset.mem_filter.mpr ⟨hw,hfar⟩
    apply z.shift.soak z.sound.sub hd hx.crowd ht
    refine z.sound.far.rings _ _ _ (s.layout_left y) z.shift.valid (z.customer_ready hx _)
      (fun j => z.shift.bulb (z.sound.sub _ ht) j) (by positivity) ?_ (z.through hx y hr)
      z.fee_loss ?_
    · gcongr
      exact (div_le_self hθ.le (Real.one_le_exp (by norm_num))).trans
        (A.le.trans (one_le_pow₀ z.shift.cap))
    · linarith [mul_le_mul_of_nonneg_right z.loss_far hd.le]
  · right
    unfold Skater.Far at hfar
    push Not at hfar
    exact hfar.imp fun p hp => ⟨hp.1,w,hp.2,hr⟩

end Glide

/-- Rink-level sparse premise. `e` is a bound on string tiers;
`X` a compact label range for customers. -/
def Glazed (r : Rink S D (a.s.m D i)) (e : ℕ) (X : Set (AutoSpace S.n F)) : Prop :=
  ((a.focus c).string false).Bounded e ∧
  ∀ y {R} (k : Hire (a.s.stock D i) R) (g : R.Groups) (j),
    r.tray.Layout k g j → FrostSparse a.s.shape false A.colors e X (a.s.blot.foot a.l)
      k g j t r.loss (r.layer y) (a.drift i)

/-- A pose (for paint) unobstructed by the far banks. -/
structure ClearPass (e : ℕ) (X : Set (AutoSpace S.n F)) (x : a.s.sites D i) : Prop where
  bound : ((a.read h x).string false).Bounded e
  label : (a.customer h client x).label ∈ X
  apart (g) : g ∈ K → s.Far g →
    FrostApart (a.s.m D i) (a.lit c g) (a.customer h client x)

namespace Glide

variable {a h c client s A K n L} (z : a.Glide h c client s A K n L)
  {e : ℕ} {X : Set (AutoSpace S.n F)} (gl : a.Glazed c A s.rink e X)

include z gl

lemma far_sparse (y) :
    (a.sNet h c s (s.left y)).Sparse (a.s.m D i) (a.sEnergy s (s.left y)) (1/s.cap^10) ∧
    ∀ x, a.ClearPass h c client s K e X x →
      ((a.sNet h c s (s.left y)).add (a.sEcho s (s.left y) x) 0).Sparse
        (a.s.m D i) (a.sEnergy s (s.left y)) (1/s.cap^10) := by
  let k := s.left y
  have lab (g : s.panel.tiles k) :
      (a.lit c g.val).label = a.s.blot.addr (a.drift i * g.val) :=
    a.addr_label ((a.focus c).site false) z.shift.on.2 _
  have matchLit (g) : FrostMatch s.proj.hire s.proj.g (some k) e (a.color i)
      (a.lit c g) (a.lampFilm h c s.proj g) := by
    refine ⟨gl.1,fun j => ?_⟩
    rw [lampFilm,a.lamp_path,dial,z.tone _ j]
  have fee : 1/s.cap^10 ≤ s.rink.loss :=
    (div_le_self zero_le_one (one_le_pow₀ z.shift.cap)).trans ((by norm_num : (1:ℝ) ≤ 4).trans z.loss_large)
  obtain ⟨h0,h1⟩ := gl.2 y _ _ _ (s.layout_left y) z.shift.valid (q := a.s.q i)
    rfl _ z.color_mem (Function.Embedding.subtype _ |>.codRestrict _ fun g =>
      s.tiles_left_sub y g.property) lab (fun g => matchLit g.val) fee
  refine ⟨h0,fun x hx => h1 ?_ hx.label ?_⟩
  · refine ⟨hx.bound,fun j => ?_⟩
    rw [a.film_path h,dial,z.tone _ j,z.sound.badge _ j]
  · intro g
    apply hx.apart _ (z.sound.sub _ g.property)
    exact (Finset.mem_filter.mp (show g.val ∈ (s.rink.layer y).filter s.Far from g.property)).2

omit z gl [GenericKit] [VelocityKit] in
lemma negative_single {K : LabelKit} {G : Geo K} {A : Lab K}
    {I : Type} [Subsingleton I] {r E m} {o : State G A} {y : I → ℝ → State G A} :
    Negative r E m o y := by
  let p := 2000 * max m 1
  have hp : 0 < p := by unfold p; positivity
  have h : 2000*m ≤ p := mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)
  exact ⟨p,p,fun _ => False,hp,le_rfl,
    by linarith [mul_le_mul_of_nonneg_right h hp.le],
    fun i j _ ne => (ne (Subsingleton.elim i j)).elim,
    fun _ hh => hh.elim,
    fun i j _ _ ne => (ne (Subsingleton.elim i j)).elim⟩

lemma fine :
    s.panel.shot.Fine (o := a.ear i) c (s.raw t) s.cap (a.s.m D i).coarse := by
  apply z.shift.fine z.sound.sub
  rintro (y | j)
  · exact ⟨le_trans (Nat.cast_le.mpr (Finset.card_le_card (s.tiles_left_sub y)))
      (z.sound.far.count y), (z.far_sparse gl y).1⟩
  · constructor
    · change ((s.panel.tiles (s.right j)).card:ℝ) ≤ _
      rw [s.tiles_right,Finset.card_singleton,Nat.cast_one]
      exact Real.one_le_exp (Real.rpow_nonneg (a.s.m D i).M_pos.le _)
    · let : Subsingleton (a.sNet h c s (s.right j)).Idx := by
        change Subsingleton ↥(s.panel.tiles (s.right j))
        rw [s.tiles_right]
        infer_instance
      exact ⟨_, le_max_left _ (s.panel.loss (s.right j)), fun _ => le_max_right _ _, negative_single⟩

end Glide
end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
