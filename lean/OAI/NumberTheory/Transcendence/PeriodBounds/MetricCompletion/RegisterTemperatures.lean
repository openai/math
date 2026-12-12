module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.UniformBases
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Templates
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities

/-!
# Temperatures on pages

Distance calibration, old and fresh reels, mixed gates.
Archimedean model. Inputs to D2 and recentering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
open Topology

variable (F : ThermalInput)

lemma rate_page (n : ℕ) (X : Type) [Finite X] [Nonempty X] :
    (F.page n X).rate = 2^n * width X := ((F.sites n).hasRate_row X).rate

lemma warm_page (n : ℕ) (X : Type) [Finite X] [Nonempty X] :
    (F.page n X).Warm :=
  ((F.sites n).hasRate_row X).warm_pow (L := Nat.card X) Nat.card_pos
    (fun _ => ⟨_, card_rowReg _ _ _⟩)

lemma allows_digit [Digit] : F.C.fire.Allows Digit.val := Digit.prime.pos

lemma k_mono {a b : ℝ} (h : a ≤ b) : F.k * a ≤ F.k * b :=
  mul_le_mul_of_nonneg_left h F.k_pos.le

/-- Sitewise control at one stage. Cf. the keying in D.Toll. -/
abbrev keyG (n : ℕ) {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] (f : X → Equiv.Perm Y) :
    F.page n X ◇ F.page n Y ⇝ F.page n X ◇ F.page n Y :=
  AdmissibleGate.perm (fun _ => byKey (fun x => Equiv.piCongrRight fun j => f (x j)))

/-- Ancient bottom in arena temperature units. We clip to be nonpositive
at every index (same eventually). -/
def bottom (j : F.J) : ℝ := min 0 (-F.M j / F.k)

lemma bottom_nonpos (j : F.J) : F.bottom j ≤ 0 := min_le_left ..

lemma bottom_le (t : ℝ) :
    ∀ᶠ j in (F.u : Filter F.J), F.bottom j ≤ t :=
  (F.tendsto.eventually (eventually_ge_atTop (-(t * F.k)))).mono fun _ h =>
    (min_le_right ..).trans ((div_le_iff₀ F.k_pos).mpr (neg_le.mp h))

lemma k_bottom :
    ∀ᶠ j in (F.u : Filter F.J), F.k * F.bottom j = -F.M j := by
  filter_upwards [F.tendsto.eventually (eventually_ge_atTop 0)] with j h
  rw [bottom, min_eq_right, mul_div_cancel₀ _ F.k_pos.ne']
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) F.k_pos.le

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] [F.Policy]

section
variable {F}

lemma Paint.emit_dup {A : Reel F.sea.Reg} {n : ℕ}
    {x : ∀ j, Dome F.C F.Bin ((A.obj n).obj j).val} {p : F.room A}
    (h : F.Paint n x p) (a : A.birth ≤ n) :
    Reel.emit a (p ⊠ p) = p :=
  ((h.pack h).emit a).unique (h.tick a)

lemma Paint.dist_sq {A : Reel F.sea.Reg} {n : ℕ}
    {x y : ∀ j, Dome F.C F.Bin ((A.obj n).obj j).val} {p q : F.room A}
    (h : F.Paint n x p) (k : F.Paint n y q) {c : ℝ}
    (d : ∀ᶠ j in (F.u : Filter F.J),
      Dist.dist (x j) (y j) ^ 2 = F.unit n ^ 2 * c) :
    Dist.dist p q ^ 2 = c := by
  refine tendsto_nhds_unique ((h.dist k).pow 2) (tendsto_const_nhds.congr' ?_)
  filter_upwards [d] with j e
  exact (by rw [div_pow, e, mul_div_cancel_left₀ _
    (pow_ne_zero _ (F.unit_pos n).ne')])

lemma paint_through_sq {A : Reel F.sea.Reg} (z : A.birth = 0)
    (u : ∀ n j, Dome F.C F.Bin ((A.obj n).obj j).val)
    (c : ℝ) (h : ∀ᶠ j in (F.u : Filter F.J),
      dist (u 0 j) ((A.obj 0).o j) ^ 2 = F.unit 0 ^ 2 * c)
    (step : ∀ n, ∀ᶠ j in (F.u : Filter F.J),
      run (F.hatch (A.next (n := n) (by simp [z])) j) (u n j ⊠ u n j) = u (n+1) j) :
    ∃ p : F.room A, ∀ n, F.Paint n (u n) p :=
  paint_through_zero z u (√(F.unit 0 ^ 2 * c)) (h.mono fun _ e => Real.le_sqrt_of_sq_le e.le) step

end

variable [Fact (FlagTests.FlagTemplateLaws F.C)]

/-- GHZ on a page, parameters in arena temperature units. -/
def flask (n : ℕ) (X : Type) [Finite X] [Nonempty X] (b t : ℝ) :
    Dome F.C F.Bin (F.page n X) :=
  Dome.ghz _ _ _ (F.k * b) (F.k * t)

section
variable (n : ℕ) {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

variable (X) in
lemma flask_zero : F.flask n X 0 0 = Dome.o _ _ (F.page n X) := by
  rw [flask, mul_zero, Dome.ghz_zero]

variable (X) in
lemma flask_max (b t : ℝ) : F.flask n X b (max b t) = F.flask n X b t := by
  rw [flask, mul_max_of_nonneg _ _ F.k_pos.le, Dome.ghz_max]
  rfl

variable (X) in
lemma dist_flask_sq {b t b' t' : ℝ} (h : b ≤ t) (k : b' ≤ t') :
    dist (F.flask n X b t) (F.flask n X b' t') ^ 2 =
      F.unit n ^ 2 * (((b - b') ^ 2 + (t - t') ^ 2) * width X) := by
  rw [flask, flask, Dome.dist_ghz_sq _ _ (F.warm_page n X)
    (F.k_mono h) (F.k_mono k), F.rate_page, unit_sq]
  ring

lemma perm_flask (e : ∀ i, F.page n X i ≃ F.page n Y i) (b t : ℝ) :
    run (AdmissibleGate.perm e) (F.flask n X b t) = F.flask n Y b t :=
  Dome.run_ghz _ _ e (F.warm_page n X) _ _

lemma map_flask (e : X ≃ Y) (b t : ℝ) :
    run (F.mapG n e) (F.flask n X b t) = F.flask n Y b t :=
  F.perm_flask n _ b t

variable (X Y) in
lemma zip_flask (b t : ℝ) :
    run (F.zipG n X Y) (F.flask n X b t ⊠ F.flask n Y b t) =
      F.flask n (X × Y) b t := by
  rw [flask, flask, Dome.pack_ghz _ _ (F.warm_page n X) (F.warm_page n Y)]
  exact Dome.run_ghz _ _ _ ((F.warm_page n X).pair (F.warm_page n Y)) _ _

variable (X) in
lemma next_flask (b t : ℝ) :
    run (F.nextG n X) (F.flask n X b t ⊠ F.flask n X b t) =
      F.flask (n+1) X b t := by
  rw [flask, Dome.pack_ghz _ _ (F.warm_page n X) (F.warm_page n X)]
  exact Dome.run_ghz _ _ _ ((F.warm_page n X).pair (F.warm_page n X)) _ _

lemma key_flask (f : X → Equiv.Perm Y)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (F.keyG n f) (F.flask n X a d ⊠ F.flask n Y b c) =
      F.flask n X a d ⊠ F.flask n Y b c :=
  Dome.ghz_ctrl _ _ _ (fun _ _ => rfl) (F.warm_page n X) (F.warm_page n Y)
    (F.k_mono ha) (F.k_mono hb) (F.k_mono hc)

end

/-! ## Old reels and mixed gates -/

abbrev umber : F.ReferenceChoice where
  Mask := {
    ok A := F.Bin.ok A ∧ A.Warm
    unit := ⟨F.Bin.unit, Safe.warm_unit⟩
    pair a b := ⟨F.Bin.pair a.1 b.1, a.2.pair b.2⟩ }
  leBin := fun _ h => h.1
  neat a := ⟨F.ok a, a.warm F.allows_digit⟩
  value A j := Dome.ghz _ _ A (F.k * F.bottom j) (F.k * 0)
  pack a b _ := Dome.pack_ghz _ _ a.2 b.2 _ _
  perm a _ e _ := Dome.run_ghz _ _ e a.2 _ _

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [F.Admit X] [F.Admit Y]

variable (X) in
lemma umber_ok : F.umber.Allows X :=
  fun n => ⟨Admit.ok n, F.warm_page n X⟩

variable (X) in
abbrev old : Reel F.sea.Reg :=
  F.umber.layer X (F.umber_ok X)

abbrev oldMap (e : X ≃ Y) : F.old X ⇝ F.old Y :=
  F.umber.map (F.umber_ok X) (F.umber_ok Y) e

variable (X Y) in
abbrev oldZip [F.Admit (X × Y)] : F.old X ◇ F.old Y ⇝ F.old (X × Y) :=
  F.umber.zip (F.umber_ok X) (F.umber_ok Y) (F.umber_ok _)

variable (X Y) in
abbrev oldTileKey (f : X → Equiv.Perm Y) :
    F.old X ◇ F.fresh Y ⇝ F.old X ◇ F.fresh Y :=
  strict (fun n => .exactly (fun _ => F.keyG n f) fun j => by
    change run (F.keyG n f) (F.flask n X (F.bottom j) 0 ⊠ Dome.o _ _ _) =
      F.flask n X (F.bottom j) 0 ⊠ Dome.o _ _ _
    rw [← F.flask_zero n Y, F.key_flask n f (F.bottom_nonpos j) le_rfl le_rfl])
    (by intro n _ _; apply reflect_invG; sea_gate j; intros; rfl)

/-! ## Reference states in the completed system -/
section
variable (X)

lemma exists_tile (b t : ℝ) :
    ∃ p : F.room (F.fresh X), ∀ n, F.Paint n (fun _ => F.flask n X b t) p :=
  paint_through_zero rfl _ (dist (F.flask 0 X b t) (Dome.o _ _ _))
    (.of_forall fun _ => le_rfl)
    (fun n => .of_forall fun _ => F.next_flask n X b t)

def tile (b t : ℝ) : F.room (F.fresh X) :=
  (F.exists_tile X b t).choose

lemma paint_tile (n : ℕ) (b t : ℝ) :
    F.Paint n (fun _ => F.flask n X b t) (F.tile X b t) :=
  (F.exists_tile X b t).choose_spec n

lemma tile_zero :
    F.tile X 0 0 = F.freshO X :=
  (F.paint_tile X 0 0 0).eq (F.paint_freshO 0) (.of_forall fun _ => F.flask_zero 0 X)

lemma dist_tile_sq {b t b' t' : ℝ} (h : b ≤ t) (k : b' ≤ t') :
    dist (F.tile X b t) (F.tile X b' t') ^ 2 =
      ((b - b') ^ 2 + (t - t') ^ 2) * width X :=
  (F.paint_tile X 0 b t).dist_sq (F.paint_tile X 0 b' t')
    (.of_forall fun _ => F.dist_flask_sq 0 X h k)

omit [F.Admit X] in
lemma ancient_sq (n : ℕ) (t t' : ℝ) :
    ∀ᶠ j in (F.u : Filter F.J),
      dist (F.flask n X (F.bottom j) t) (F.flask n X (F.bottom j) t') ^ 2 =
        F.unit n ^ 2 * ((t - t') ^ 2 * width X) := by
  filter_upwards [F.bottom_le t, F.bottom_le t'] with j h k
  rw [F.dist_flask_sq n X h k]
  ring

lemma exists_beam (t : ℝ) :
    ∃ p : F.room (F.old X), ∀ n, F.Paint n (fun j => F.flask n X (F.bottom j) t) p :=
  paint_through_sq rfl _ _ (F.ancient_sq X 0 t 0)
    (fun n => .of_forall fun j => F.next_flask n X (F.bottom j) t)

def beam (t : ℝ) : F.room (F.old X) :=
  (F.exists_beam X t).choose

lemma paint_beam (n : ℕ) (t : ℝ) :
    F.Paint n (fun j => F.flask n X (F.bottom j) t) (F.beam X t) :=
  (F.exists_beam X t).choose_spec n

lemma paint_beam_ghz (n : ℕ) (t : ℝ) :
    F.Paint n (fun j => Dome.ghz _ _ _ (-F.M j) (F.k * t)) (F.beam X t) :=
  (F.paint_beam X n t).congr (F.k_bottom.mono fun _ e => by rw [flask, e])

lemma dist_beam_sq (t t' : ℝ) :
    dist (F.beam X t) (F.beam X t') ^ 2 = (t - t') ^ 2 * width X :=
  (F.paint_beam X 0 t).dist_sq (F.paint_beam X 0 t') (F.ancient_sq X 0 t t')

def beamLine : Line (F.room (F.old X)) where
  path := F.beam X
  speed := √(width X)
  dist_eq s t := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [dist_beam_sq, mul_pow, Real.dist_eq, sq_abs,
      Real.sq_sqrt (width_nonneg X)]

end

lemma map_tile (e : X ≃ Y) (b t : ℝ) :
    run (F.freshMap e) (F.tile X b t) = F.tile Y b t :=
  ((F.paint_tile X 0 b t).act (g := F.freshMap e) strict_ok le_rfl).eq
    (F.paint_tile Y 0 b t) (.of_forall fun _ => F.map_flask 0 e _ _)

variable (X Y) in
lemma zip_tile [F.Admit (X × Y)] (b t : ℝ) :
    run (F.freshZip X Y) (F.tile X b t ⊠ F.tile Y b t) = F.tile (X × Y) b t :=
  (((F.paint_tile X 0 b t).pack (F.paint_tile Y 0 b t)).act (g := F.freshZip X Y)
    strict_ok le_rfl).eq (F.paint_tile _ 0 b t) (.of_forall fun _ => F.zip_flask 0 X Y _ _)

lemma map_beam (e : X ≃ Y) (t : ℝ) :
    run (F.oldMap e) (F.beam X t) = F.beam Y t :=
  ((F.paint_beam X 0 t).act (g := F.oldMap e) strict_ok le_rfl).eq
    (F.paint_beam Y 0 t) (.of_forall fun _ => F.map_flask 0 e _ _)

variable (X Y) in
lemma zip_beam [F.Admit (X × Y)] (t : ℝ) :
    run (F.oldZip X Y) (F.beam X t ⊠ F.beam Y t) = F.beam (X × Y) t :=
  (((F.paint_beam X 0 t).pack (F.paint_beam Y 0 t)).act (g := F.oldZip X Y)
    strict_ok le_rfl).eq (F.paint_beam _ 0 t) (.of_forall fun _ => F.zip_flask 0 X Y _ _)

variable (X Y) in
lemma oldTileKey_fix (f : X → Equiv.Perm Y) {b c d : ℝ} (hb : b ≤ c) (hc : c ≤ d) :
    run (F.oldTileKey X Y f) (F.beam X d ⊠ F.tile Y b c) = F.beam X d ⊠ F.tile Y b c := by
  have p := (F.paint_beam X 0 d).pack (F.paint_tile Y 0 b c)
  exact (p.act (g := F.oldTileKey X Y f) strict_ok le_rfl).eq p
    ((F.bottom_le b).mono fun _ ha => F.key_flask 0 f ha hb hc)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
