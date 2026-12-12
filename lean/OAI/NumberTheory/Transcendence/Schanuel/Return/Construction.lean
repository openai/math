module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Products
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Coordinates
public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSteps
public import OAI.NumberTheory.Transcendence.Schanuel.Register.BasisChange
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalRegister
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Projection

/-!
# The return projector: proofs

We prove `Return.Facts`.

* `Stage` (full-width): rotations used in painting commute with horizontal matrices;
  fixed points are stable under changes of horizontal frame. For wide rotations this
  calculation is on *padded* nodes so that composition of arrows applies.
* `ProjectionLaws`: uses joint projection in normal classes. In particular we couple a
  projector with a second projector on the high bits. We use an order-graph
  argument, with order up to zero squared distance (oriented one way only).
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth Register
open scoped Alphabet

variable [StateSpace.Facts]
variable {ι α β : Type} {M : DigitScale ι}
variable {s : RotationTree ι GaussianGL → Prop}

/-! ## Stage -/

section

open FullRegister MovingFlags Twin

variable [DigitScale.Facts]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {x : FullRegister M (α ⊕ α)} {y : FullRegister M (β ⊕ β)}
variable {A : Matrix β α (UltraGerm M.U ℂ)}
variable {g : ι → GaussianGL} {p : RotationTree ι GaussianGL}

theorem rotor_eq (hg : BoundedGaussianGL M g) (hx : Padded x) :
    rotor g x = turn (wire α M.U g) x :=
  le_antisymm
    ((wire_arrow ..).mp (arrow_turn ..))
    ((wire_arrow_inv ..).mp (arrow_turn_inv (wire_wide hg) hx))

theorem padded_rotor (hg : BoundedGaussianGL M g) (hx : Padded x) :
    Padded (rotor g x) := by
  rw [rotor_eq hg hx]
  exact hx.turn (wire_wide hg)

theorem horizontal_rotor (hg : BoundedGaussianGL M g) (hx : Padded x) (hy : Padded y)
    (ha : M.Wide A) (h : Arrow (across A) x y) :
    Arrow (across A) (rotor g x) (rotor g y) := by
  rw [rotor_eq hg hx, arrow_from_turn (wire_wide hg).fwd (across_all ha) hx
    (padded_rotor hg hy), ← interchange]
  exact ((wire_arrow g y (rotor g y)).mpr le_rfl).mul_wide h (wire_wide hg).fwd
    (across_all ha) hx (padded_rotor hg hy)

theorem padded_paint (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x) :
    Padded (paint p x) :=
  paint_prop Padded (fun hg => padded_rotor hg)
    Padded.vgeo (fun du h => du.padded_of_rim h _) hp hx.band hx

theorem horizontal_paint (hp : p.Limited (BoundedGaussianGL M))
    (hx : Padded x) (hy : Padded y) (ha : M.Wide A)
    (h : Arrow (across A) x y) :
    Arrow (across A) (paint p x) (paint p y) := by
  refine (paint_rel (fun x y => Arrow (across A) x y ∧ Padded x ∧ Padded y) ?_ ?_ ?_
    hp hx.band hy.band ⟨h, hx, hy⟩).1
  · rintro g x y hg ⟨h,hx,hy⟩
    exact ⟨horizontal_rotor hg hx hy ha h, padded_rotor hg hx, padded_rotor hg hy⟩
  · rintro x y x' y' ⟨h,hx,hy⟩ ⟨h',hx',hy'⟩ t
    exact ⟨h.map.vgeo h'.map _, hx.vgeo hx' _, hy.vgeo hy' _⟩
  · intro u v du dv hv
    exact ⟨dv.map_of_rim du (fun z => (hv z).1.map) _,
      du.padded_of_rim (fun z => (hv z).2.1) _,
      dv.padded_of_rim (fun z => (hv z).2.2) _⟩

theorem maxwell_paint (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x)
    (h : Maxwell M x) :
    Maxwell M (paint p x) := by
  rw [maxwell_iff]
  intro z hz
  rw [← across_scalar]
  apply horizontal_paint hp hx hx (DigitScale.Small.wide hz.smul_one)
  rw [across_scalar]
  exact h z hz

variable {A' : Matrix α β (UltraGerm M.U ℂ)}

theorem paint_across (hp : p.Limited (BoundedGaussianGL M)) (ha : M.WideGL A A')
    (hx : Padded x) :
    paint p (turn (across A) x) = turn (across A) (paint p x) :=
  have e := across_gl ha
  have hy := hx.turn e
  ((turn_eq_iff e (padded_paint hp hx) (padded_paint hp hy)).mpr
    ⟨horizontal_paint hp hx hy ha.fwd (arrow_turn ..),
      horizontal_paint hp hy hx ha.bwd (arrow_turn_inv e hx)⟩).symm

theorem fast_across (hw : Modest M s) (ha : M.WideGL A A')
    (hx : Padded x) (h : MetricFixed s x) :
    MetricFixed s (turn (across A) x) := by
  intro p hp
  rw [paint_across (hw p hp) ha hx, sq_turn (across_gl ha) (padded_paint (hw p hp) hx) hx]
  exact h p hp

theorem fast_turn_pair (hw : Modest M s) (ha : M.WideGL A A')
    {a b : FullRegister M α} (hx : Padded a) (hy : Padded b)
    (h : MetricFixed s (pair a b)) :
    MetricFixed s (pair (turn A a) (turn A b)) := by
  rw [← turn_pair]
  exact fast_across hw ha (padded_pair.mpr ⟨hx, hy⟩) h

private theorem theStage : Stage M s α where
  fast_turn hw ha := fast_turn_pair hw ha
  fast_push hw ha hx hy h := by
    rw [← turn_eq_push ha hx, ← turn_eq_push ha hy]
    exact fast_turn_pair hw ha.wide hx hy h

end

/-! ## ProjectionLaws -/

open LimitState

variable {B : ScaledFamily ι} {n m : ι → ℕ} [Finite α]

section

variable {x y r : Register B n (α ⊕ α)}

theorem firm_if_hot (hx : Here (anchor _ _ 1) x) (fx : MetricFixed s x) :
    Firm s x := by
  intro p hp
  have hle := hx.normal.stop_le (paint_band p hx.band).upper (SqLE.of_eq (fx p hp))
  exact eq_of_length_le hle (length_paint ..).ge

private theorem kernel_rel (h : m ≤ n) {z : Register B m (α ⊕ α)}
    (hx : SqLE (highBits m x) z) (p : RotationTree ι GaussianGL) :
    SqLE (highBits m (paint p x)) (paint p z) :=
  (SqLE.of_le (paint_highBits p h x)).trans
    (hx.map (paint p) (paint_mono p) (sq_paint p))

theorem firm_above (h : m ≤ n) {z : Register B m (α ⊕ α)} (hx : MetricFixed s x)
    (hz : MetricFixed s z) (hn : Here (anchor _ _ 1) z)
    (hb : Band 0 1 x) (hle : z ≤ highBits m x) :
    Firm s (highBits m x) := by
  intro p hp
  have floor : z ≤ paint p (highBits m x) :=
    (firm_if_hot hn hz p hp).ge.trans (paint_mono p hle)
  suffices hi : SqLE (highBits m x) (paint p (highBits m x)) from
    (eq_of_length_le (hi.le <| (Soft.of_le (hb.highBits h).upper).trans
      (hn.normal.soft.trans (Soft.of_le floor))) (length_paint ..).le).symm
  refine SqLE.trans ?_ (kernel_rel (x := x) h (.refl _) p)
  rw [highBits_grade h, highBits_grade h]
  exact (SqLE.of_eq (sq_backwards (hx p hp))).gradeKernel (tile_bitsChart _)

/-- Paints treated as candidate recurrent operations. -/
theorem Seat.nice (hr : Seat s r) :
    Nice (fun p : {p // s p} => paint p.val) r where
  band := hr.band
  stays _ _ hb := paint_band _ hb
  seed p := hr.fast p.1 p.2
  D_le _ _ _ _ _ := D_paint ..
  sq_le _ _ _ _ _ _ := sq_paint ..

private theorem fixed_iff :
    Fixed (fun p : {p // s p} => paint p.val) r x ↔ Here r x ∧ MetricFixed s x :=
  ⟨fun h => ⟨h.toHere, fun p hp => h.sq_turn ⟨p,hp⟩⟩,
    fun h => ⟨h.1, fun p => h.2 p.1 p.2⟩⟩

variable [CAT.UL.Free B.U]

theorem Seat.presses (hr : Seat s r) (hx : Here r x) :
    Here r (press s r x) ∧ MetricFixed s (press s r x) :=
  fixed_iff.mp (hr.nice.project_fixed hx)

theorem Seat.press_prop_here (hr : Seat s r) (P : Register B n (α ⊕ α) → Prop)
    (hx : Here r x)
    (hl : ∀ {u a}, (∀ k : ℕ, Here r (u k)) → Here r a →
      (∀ k, P (u k)) → SqLim u a → P a)
    (hg : ∀ {a b}, Here r a → Here r b → P a → P b → ∀ t, P (geo a b t))
    (ht : ∀ p, s p → ∀ {a b}, Here r a → P a → Here r b → LimitState.sq (paint p a) b = 0 → P b) :
    P x → P (press s r x) :=
  hr.nice.project_rel_here hr.nice (fun x _ => P x) hx hx
    (fun hu _ ha _ h l _ => hl hu ha h l) (fun ha _ hc _ => hg ha hc)
    fun p _ _ ha _ h => ht _ p.2 ha h (hr.nice.turn_here p ha) (hr.nice.turn_zero p ha)

theorem presses_highBits (h : m ≤ n) {r' : Register B m (α ⊕ α)}
    (hr : Seat s r) (hr' : Seat s r') (hn : Normal r' (highBits m r)) (hx : Here r x) :
    highBits m (press s r x) ≤ press s r' (highBits m x) := by
  have hi {a} (ha : Here r a) : Here r' (highBits m a) :=
    ⟨ha.band.highBits h, hn.trans (ha.normal.highBits h)⟩
  -- Both sides are in one normal class, so d-order suffices.
  refine ((hi (hr.presses hx).1).normal₂ (hr'.presses (hi hx)).1).le_iff.mpr ?_
  refine hr.nice.project_rel hr'.nice (fun a b => SqLE (highBits m a) b) hx (hi hx)
    ?_ ?_ ?_ (.refl _)
  · intro u _ a _ hu ha hb
    have ha' : SqLim (fun k => highBits m (u k)) (highBits m a) := by
      simp_rw [highBits_grade h]
      exact ha.gradeKernel (tile_bitsChart _)
    exact SqLE.of_lim ha' hb hu
  · intro a _ c _ ha hc t
    refine SqLE.trans (SqLE.of_le ?_) (ha.geo hc t)
    exact (highBits_le h).mpr ((map_high h a).geo (map_high h c) t)
  · intro p _ _ ha
    exact kernel_rel h ha p.val

end

private theorem fast_reflect {r x : Register M.toScaledFamily n (α ⊕ α)}
    (hs : Charged s) (he : ∃ a b, pair a b = r)
    (hx : Here r x) (fx : MetricFixed s x) :
    paint (.const (phase (-1) 1)) x = x := by
  refine Normal.eq ?_ (fx _ hs.reflect_ok)
  have hr := (reflect_iff M r).mpr he
  refine Normal.trans (Normal.symm ?_) hx.normal
  rw [← hr, paint_const, paint_const]
  exact hx.normal.relabel (.addEquiv (fun i => rotorAdd _ _ _))

-- Keep instance local.
omit [StateSpace.Facts] in
theorem free_mantle (M : DigitScale ι) : CAT.UL.Free M.U :=
  ⟨M.N, M.N_tendsto⟩

attribute [local instance] free_mantle

private theorem theStudio : ProjectionLaws M s n α where
  here_press hr hx := (hr.presses hx).1
  fast_press hr hx := (hr.presses hx).2
  press_fast hr hx fx := hr.nice.project_eq (fixed_iff.mpr ⟨hx,fx⟩)
  D_press hr := hr.nice.D_project
  press_rel R hr hx hy hlim hgeo hp :=
    hr.nice.project_rel hr.nice R hx hy hlim hgeo fun p => hp _ p.2
  highBits_press h := presses_highBits h
  firm_hot := firm_if_hot
  firm_highBits h := firm_above h
  pair_fit hs hr he hx :=
    (pair_fit_iff M ..).mpr (fast_reflect hs he (hr.presses hx).1 (hr.presses hx).2)
  fast_reindex := MetricFixed.reindex
  fast_braid := MetricFixed.braid
  fast_pair := MetricFixed.hpair

omit [StateSpace.Facts] in
theorem Facts.of_estimates [DigitScale.Facts] : Facts where
  projectionLaws _ := theStudio
  stage _ := theStage

end OAI.NumberTheory.Transcendence.Schanuel.Return
