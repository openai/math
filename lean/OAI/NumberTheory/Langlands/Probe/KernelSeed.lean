module

public import OAI.NumberTheory.Langlands.Probe.Root.PusherAPI
public import OAI.NumberTheory.Langlands.Probe.Slippage
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.CompareBasic
public import OAI.NumberTheory.Langlands.Probe.Ready
public import OAI.NumberTheory.Langlands.ProbePeak
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Euler.Degree

/-!
# Root itinerary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Root

open _root_.CategoryTheory DG

variable {d : ℕ} {z : Unit → ℂ}

/-- Root path/parameter unrolling. -/
def wave (d : ℕ) (z : Unit → ℂ) : Fin d → ℂ :=
  fun i => z () - i.val

lemma wave_upper (hz : z ∈ upper) : wave d z ∈ upper :=
  fun _ => by simpa [wave] using hz ()

lemma wave_trace (z) (w) :
    traceAt (wave d z) 0 w = wave d (traceAt z 0 w) := by
  ext; simp [traceAt,wave,spot]; ring

/-- Same offsets at laid-out staircase. -/
def row (d : ℕ) (x : Unit → ℤ) := stair d (x ())

lemma wave_temp {x R} (b : Temperate z x R) : Temperate (wave d z) (row d x) R :=
  ⟨fun i => by simpa [row,stair,wave,add_comm ((x () : ℤ) : ℝ),← add_assoc] using b.1 (),
    fun i => by simpa [wave] using b.2 ()⟩

lemma wave_angle (z) (x) (i : Fin d) (δ : ℤ) :
    angle (wave d z i) ↑(row d x i + δ) = angle (z ()) ↑(x () + δ) := by
  unfold angle wave row stair
  push_cast
  ring_nf

lemma wave_angle' (z) (x) (i : Fin d) :
    angle (wave d z i) (row d x i) = angle (z ()) (x ()) := by
  simpa using wave_angle z x i 0

lemma exc {f g : Fin d → ℝ} {k : ℤ} (l : 0 ≤ k) (e : Fin d ≃ Fin d)
    (all : ∀ i, f i - g i ≤ 1) (fine : ∀ i, k ≤ (e i).val → f i ≤ g i) :
    ∑ i, f i ≤ ∑ i, g i + (k : ℝ) := by
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (g := fun i => if ((e i).val : ℤ) < k then 1 else 0)
    (fun i _ => by split; exact all i; exact sub_nonpos.mpr (fine i (by omega)))).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one]
  have : ({i | ((e i).val : ℤ) < k} : Finset _).card ≤ k.toNat := by
    rw [← Finset.card_range k.toNat]
    exact Finset.card_le_card_of_injOn (fun i => (e i).val)
      (fun i h => Finset.mem_range.mpr (by beta_reduce; simp at h; omega))
      ((Fin.val_injective.comp e.injective).injOn)
  exact_mod_cast (show (_ : ℤ) ≤ k from (Int.ofNat_le.mpr this).trans_eq (Int.toNat_of_nonneg l))

lemma wave_left (z) (x) :
    left (dims d) (wave d z) (realInt (row d x)) = left (one d) z (realInt x) := by
  simp [left,dims,one,realInt,wave_angle',mul_sub]

lemma wave_right (z) (x) :
    right (dims d) (wave d z) (realInt (row d x)) = right (one d) z (realInt x) := by
  simp [right,dims,one,realInt,wave_angle']

lemma stair_left (hz : z ∈ upper) (x : Unit → ℤ) {j} (hj : j ∈ box (one d) 0) :
    ∃ y, Stair ((x+j) ()) y ∧
      left (dims d) (wave d z) (realInt (y-1)) ≤ left (one d) z (realInt (x-1)) + toll j := by
  obtain ⟨l,h⟩ : 0 ≤ j () ∧ j () ≤ d := box_zero.mp hj ()
  let y (i : Fin d) := x () + i.val + (if ↑(i).val < j () then (d:ℤ) else 0)
  have s : Stair ((x+j) ()) y := by
    constructor
    · intro i k; unfold y; split_ifs <;> omega
    · intro i; simp [y]; split <;> omega
  refine ⟨y,s,?_⟩
  rw [← wave_left,show toll j = (j () : ℝ) by simp [toll]]
  unfold left
  apply exc l (Equiv.refl _)
  · intro i
    simp only [dims,Nat.cast_one,one_mul]
    have h := wave_upper hz i
    rw [sub_sub_sub_cancel_left]
    exact (sub_le_self _ (angle_pos h _).le).trans (angle_lt_one h _).le
  · intro i g
    have n : ¬ ↑(i).val < j () := not_lt.mpr g
    have : realInt (y-1) i = realInt (row d (x-1)) i := by simp [realInt,row,stair,y,n]; ring
    rw [this]

lemma stair_right (hz : z ∈ upper) (x : Unit → ℤ) {j} (hj : j ∈ box (one d) 0) :
    ∃ y, Stair ((x-j) ()) y ∧
      right (dims d) (wave d z) (realInt (y+1)) ≤ right (one d) z (realInt (x+1)) + toll j := by
  obtain ⟨l,h⟩ : 0 ≤ j () ∧ j () ≤ d := box_zero.mp hj ()
  let y (i : Fin d) := x () + i.val - (if ↑(i.rev).val < j () then (d:ℤ) else 0)
  have s : Stair ((x-j) ()) y := by
    constructor
    · intro i k; unfold y; split_ifs <;> omega
    · intro i; simp [y,Fin.val_rev]; split <;> omega
  refine ⟨y,s,?_⟩
  rw [← wave_right,show toll j = (j () : ℝ) by simp [toll]]
  unfold right
  apply exc l Fin.revPerm
  · intro i
    simp only [dims,Nat.cast_one,one_mul]
    have h := wave_upper hz i
    exact (sub_le_self _ (angle_pos h _).le).trans (angle_lt_one h _).le
  · intro i g
    have n : ¬ ↑(i.rev).val < j () := not_lt.mpr g
    have : realInt (y+1) i = realInt (row d (x+1)) i := by simp at n; simp [realInt,row,stair,y,not_lt.mpr n]; ring
    rw [this]

lemma dim_wave (d) : dim (dims d) = d := by simp [dim,dims]

lemma dim_field (d) : dim (one d) = d := by simp [dim,one]

variable [SeedAPI] {T : DGCat.{0}} [Stable T] {P : Price T.triCat}
  {V : (Fin d → ℂ) → Price (rootCat d T)} {r : TollRate}

abbrev Outlook (P : Price T.triCat) (V : (Fin d → ℂ) → Price (rootCat d T)) (r : TollRate) :=
  Forecast (dims d) (fun y => see y) P V r

lemma after (Y : rootCat d T) (x) :
    cell ((harvest d T).obj Y) x = cell Y (diagonal d (x ())) :=
  congrArg (fun F => CategoryTheory.Functor.obj F Y) (see_harvest d T (x ()))

namespace Pusher

variable [RectangleAPI.{0}] [OrchidAPI.{0}] (U : Pusher d T)
    (h : Outlook P V r) (hz : z ∈ upper) {p : ℝ}
include U h hz

lemma issue_low {X} (x) {j} (hj : j ∈ box (one d) 0)
    (a : (V (wave d z)).Low p (U.up.obj X)) :
    P.Low (p + left (one d) z (realInt (x-1)) + toll j) (cell X (x+j)) := by
  obtain ⟨y,s,l⟩ := stair_left hz x hj
  have := tuft_ne d
  exact P.low_mono (P.low_retract (U.copies s X).retract.some
    (h.eval_low (wave_upper hz) y a)) (by linarith)

lemma redeem_low {X} (x)
    (a : ∀ j ∈ box (one d) 0, P.Low (p + toll j) (cell X (x+j))) :
    (V (wave d z)).Low (p + right (one d) z (realInt x)) (U.up.obj X) := by
  rw [← wave_right]
  refine (h.redeem (wave_upper hz)).low (row d x) (fun e b =>
    (RectangleAPI.law (U.up.obj X)).low P.toCuts (x ()) ?_ e (box_zero.mp b))
  intro t l g y s
  refine (U.copies s X).low P.toCuts ?_
  simpa only [toll, Fintype.sum_unique] using! a (pt t) (box_zero.mpr fun _ => ⟨l,g⟩)

lemma issue_ge {X} (x) {j} (hj : j ∈ box (one d) 0)
    (a : (V (wave d z)).Ge p (U.up.obj X)) :
    P.Ge (p - right (one d) z (realInt (x+1)) - toll j) (cell X (x-j)) := by
  obtain ⟨y,s,l⟩ := stair_right hz x hj
  have := tuft_ne d
  exact Thread.ge_mono P (P.ge_retract (U.copies s X).retract.some
    (h.eval_ge (wave_upper hz) y a)) (by linarith)

lemma redeem_ge {X} (x)
    (a : ∀ j ∈ box (one d) 0, P.Ge (p - toll j) (cell X (x-j))) :
    (V (wave d z)).Ge (p - left (one d) z (realInt x)) (U.up.obj X) := by
  rw [← wave_left]
  refine (h.redeem (wave_upper hz)).ge (row d x) (fun e b =>
    (RectangleAPI.law (U.up.obj X)).ge P.toCuts (x ()) ?_ e (box_zero.mp b))
  intro t l g y s
  refine (U.copies s X).ge P.toCuts ?_
  simpa only [toll, Fintype.sum_unique] using! a (pt t) (box_zero.mpr fun _ => ⟨l,g⟩)

lemma eval_mass {R x} (b : Temperate z x R) (X) :
    mult d * P.mass (cell X x) ≤ r.cost R * (V (wave d z)).mass (U.up.obj X) :=
  ((U.copies (stair_ok d (x ())) X).mass P).symm.trans_le
    ((h.meter (wave_upper hz)).eval (wave_temp b) _)

lemma recover_mass {R x} (b : Temperate z x R) (X) {e : ℝ} (pos : 0 ≤ e)
    (a : ∀ j ∈ box (one d) x, P.mass (cell X j) ≤ e) :
    (V (wave d z)).mass (U.up.obj X) ≤ r.cost R * (4^d * (mult d * e)) := by
  refine (h.meter (wave_upper hz)).recover (wave_temp b) _ (by positivity) ?_
  intro y c
  obtain ⟨f,rfl⟩ : ∃ f, y = row d x + f := ⟨_,(add_sub_cancel (row d x) y).symm⟩
  refine (RectangleAPI.law (U.up.obj X)).mass P (x ()) ?_ f
    (fun i => by simpa [dims] using c i)
  intro t l g y s
  rw [(U.copies s X).mass P]
  exact mul_le_mul_of_nonneg_left (a _ (by intro; simp [one,l,g])) (by positivity)

lemma mill_low (x) (c : ℝ) (l : adjacent (one d) z x ≤ c) :
    (V (wave d z)).SendsLow (V (wave d z)) U.mill c := by
  intro p Y a
  unfold adjacent at l
  refine (V _).low_mono (U.redeem_low h hz (p := p + left (one d) z (realInt x))
    (X := (harvest d T).obj Y) (x+1) ?_) (by linarith)
  intro j b
  obtain ⟨y,s,t⟩ := stair_left hz (x+1) b
  rw [add_sub_cancel_right] at t
  rw [after]
  refine P.low_mono (h.eval_low (wave_upper hz) _ a) ?_
  rw [add_assoc p]
  refine add_le_add le_rfl ((left_mono _ (wave_upper hz) ?_).trans t)
  intro i
  simp [realInt,diagonal]
  exact_mod_cast (s.bounds i).1

lemma mill_bounded :
    (V (wave d z)).MapBounded (V (wave d z)) U.mill where
  phase := by
    let a := adjacent (one d) z 0
    let b : ℝ := dim (dims d)
    let c := left (one d) z (realInt 0)
    refine ⟨max a (b+c), ?_,U.mill_low h hz 0 _ (le_max_left ..)⟩
    intro p Y g
    refine Thread.ge_mono _ (U.redeem_ge h hz (p := p-b)
      (X := (harvest d T).obj Y) 0 ?_) ?_
    · intro j t
      rw [after]
      exact Thread.ge_mono _ (h.eval_ge (wave_upper hz) _ g)
        ((sub_le_self _ (toll_nonneg t)).trans (sub_le_sub_left (right_le _ (wave_upper hz) _) _))
    · rw [sub_sub]
      exact sub_le_sub_left (le_max_right ..) _

  mass := by
    choose c _ t using h.eval_mass (wave_upper hz)
    obtain ⟨R,B⟩ := exists_temperate z 0
    obtain ⟨k,l⟩ := ((finite_box (one d) 0).image (fun x => c (diagonal d (x ())))).bddAbove
    refine ⟨r.cost R * (4^d * (mult d * max 0 k)),fun Y => ?_⟩
    rw [mul_assoc,mul_assoc,mul_assoc]
    refine U.recover_mass h hz B ((harvest d T).obj Y)
      (mul_nonneg (le_max_left ..) ((V _).mass_nonneg Y)) (fun j g => ?_)
    rw [after]
    exact (t _ Y).trans (mul_le_mul_of_nonneg_right ((l ⟨j,g,rfl⟩).trans (le_max_right ..))
      ((V _).mass_nonneg Y))

variable [Price.RelationAPI] [PusherAPI]

lemma mill_strict : (V (wave d z)).SendsLow (V (wave d z)) U.mill 0 := by
  obtain ⟨G,e⟩ := PusherAPI.enh U
  have t := h.holo_trace (wave_upper hz)
  let W w := V (traceAt (wave d z) 0 w)
  have g := Price.RelationAPI.low W W G
  rw [e] at g
  rw [← traceAt_zero (wave d z)]
  refine propagate_adjacent (one d) hz g t t
    (fun _ hw => ⟨h.complete _,h.complete _,?_⟩) ?_
  · unfold W; rw [wave_trace]
    exact U.mill_bounded h (traceAt_upper hz _ hw)
  · intro w hw x b l
    rw [zero_add] at l
    unfold W
    rw [wave_trace]
    exact U.mill_low h (traceAt_upper hz _ hw) x _ l.le

lemma viable : Viable U (V (wave d z)) P.toCuts (d+1) where
  upper {p X} a y := h.eval_ge (wave_upper hz) y ((V _).high_ge a) (by
    exact sub_lt_sub_left ((right_le _ (wave_upper hz) _).trans_lt (by rw [dim_wave]; linarith)) _)
  lower a y := P.low_mono (h.eval_low (wave_upper hz) y a)
    (add_le_add le_rfl ((left_le _ (wave_upper hz) _).trans (by rw [dim_wave]; linarith)))
  stable a := by simpa using U.mill_strict h hz a

  saves {p X} a := by
    refine (V _).low_mono (U.redeem_low h hz (p := p) 0 ?_)
      (add_le_add le_rfl ((right_le _ hz _).trans (by rw [dim_field]; linarith)))
    intro j b
    rw [zero_add]
    exact P.low_mono (a (j ()) (box_zero.mp b ()).1 (box_zero.mp b ()).2)
      (le_add_of_nonneg_right (toll_nonneg b))

end Pusher
end OAI.NumberTheory.Langlands.Probe.Root

/-!
# Harvest the unary estimate
-/

namespace OAI.NumberTheory.Langlands.Probe

open DG

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {A : DGCat.{0}} [Stable A]
 {P : Price A.triCat} {W : Price (cat ℤ d A).triCat}
 {z : ι → ℂ} {r : TollRate}

lemma Issue.complete [Price.DiagPeakAPI]
    (i : Issue d (tests ℤ d A) P W z z)
    (m : Meter d (tests ℤ d A) P W z r) (hz : z ∈ upper) (pc : P.Complete) :
    W.Complete := by
  refine Price.Peaks.probe ?_ pc ?_
  · have := (finite_box d 0).to_subtype
    obtain ⟨R,t⟩ := exists_temperate z 0
    exact Price.Peaks.finite (fun x : box d 0 => corner d x.val) (r.cost R)
      (fun X e pos a => m.recover t X pos (fun x g => a ⟨x,g⟩))
  · intro x
    obtain ⟨R,t⟩ := exists_temperate z x
    refine ⟨⟨dim d,?_,?_⟩, r.cost R,m.eval t⟩
    · intro _ _ g
      have a := i.ge x (zero_mem_box_zero d) g
      rw [sub_zero,toll_zero,sub_zero] at a
      exact Thread.ge_mono _ a (sub_le_sub_left (right_le d hz _) _)
    · intro _ _ l
      have a := i.low x (zero_mem_box_zero d) l
      rw [add_zero,toll_zero,add_zero] at a
      exact P.low_mono a (add_le_add le_rfl (left_le d hz _))

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe.Root

open DG

def spread (d : ℕ) (r : TollRate) : TollRate where
  cost R := r.cost R * 4^d
  pos _ := mul_pos (r.pos _) (by positivity)

lemma mult_real (d) : 0 < (mult d : ℝ) := by exact_mod_cast mult_pos d

variable [SeedAPI] {d : ℕ} {T : DGCat.{0}} [Stable T] {P : Price T.triCat}
  {V : (Fin d → ℂ) → Price (rootCat d T)} {r : TollRate}
  {z : Unit → ℂ}

abbrev Scanned (U : Pusher d T) (V : (Fin d → ℂ) → Price (rootCat d T))
    (z : Unit → ℂ) (W : Price (fieldCat d T)) :=
  W.Display ((V (wave d z)).scale (mult d : ℝ)⁻¹ 0) U.up

namespace Scanned

variable {U : Pusher d T} {W : Price (fieldCat d T)}
    (s : Scanned U V z W) (h : Outlook P V r) (hz : z ∈ upper)

include s

lemma lo {p X} : W.Low p X ↔ (V (wave d z)).Low p (U.up.obj X) := by
  rw [← s.low_iff, Price.scale_low, sub_zero]

lemma hi {p X} : W.Ge p X ↔ (V (wave d z)).Ge p (U.up.obj X) := by
  rw [← s.ge_iff, Price.scale_ge, sub_zero]

lemma mass_up (X) : (V (wave d z)).mass (U.up.obj X) = mult d * W.mass X := by
  rw [← s.mass,Price.scale_mass _ (inv_pos.mpr (mult_real _)),mul_inv_cancel_left₀ (mult_real _).ne']

variable [RectangleAPI.{0}] [OrchidAPI.{0}]
include h hz

lemma issue : Issue (one d) (tests ℤ _ T) P W z z where
  low x _ j a := U.issue_low h hz x j (lo s |>.mp a)
  ge x _ j a := U.issue_ge h hz x j (hi s |>.mp a)

lemma redeem : Redeem (one d) (tests ℤ _ T) P W z where
  low x a := lo s |>.mpr (U.redeem_low h hz x a)
  ge x a := hi s |>.mpr (U.redeem_ge h hz x a)

lemma meter : Meter (one d) (tests ℤ _ T) P W z (spread d r) where
  eval {x R} b X := by
    have a := U.eval_mass h hz b X
    rw [s.mass_up,mul_left_comm] at a
    refine ((mul_le_mul_iff_right₀ (mult_real d)).mp a).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (r.pos _).le ?_) (W.mass_nonneg X))
    exact one_le_pow₀ (by norm_num)
  recover b X _ pos a := by
    have c := U.recover_mass h hz b X pos a
    rw [s.mass_up,← mul_assoc (r.cost _),mul_left_comm (r.cost _ * _)] at c
    exact (mul_le_mul_iff_right₀ (mult_real d)).mp c

end Scanned

variable {U : Pusher d T} {W : (Unit → ℂ) → Price (fieldCat d T)}
    (s : ∀ z ∈ upper, Scanned U V z (W z)) (h : Outlook P V r)
include s h

open MvPolynomial in
lemma scan_stamp [RectangleAPI.{0}] [OrchidAPI.{0}] (X : fieldCat d T) :
    Stamp (one d) Int.cast (fun x => P.Z (cell X x)) upper (fun z => (W z).Z X) := by
  let L : (Unit → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun z _ => z (), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let b : Fin d → ℂ := fun i => i.val
  obtain ⟨p,k,f,g⟩ := h.charge (U.up.obj X)
  refine ⟨C (mult d : ℂ)⁻¹ * Euler.pull b L p, ?_, ?_, ?_⟩
  · intro i
    refine (degreeOf_mul_le ..).trans ?_
    rw [degreeOf_C,zero_add]
    exact (degreeOf_le_totalDegree ..).trans ((Euler.totalDegree_pull_le ..).trans
      (by simpa [dim_wave,one] using total_le_dim _ k))
  · intro x
    rw [_root_.map_mul,eval_C,Euler.eval_pull,
      show b + L (Int.cast ∘ x) = Int.cast ∘ row d x by ext; simp [b,L,row,stair,add_comm], ← f]
    have a := (U.copies (stair_ok d (x ())) X).charge P
    exact (eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast (mult_pos d).ne')).mpr a.symm
  · intro z hz
    beta_reduce at g ⊢
    rw [← (s _ hz).charge,Price.scale_Z _ (inv_pos.mpr (mult_real _)),g _ (wave_upper hz)]
    simp [Euler.eval_pull,show b + -L z = -wave d z by ext; simp [b,L,wave,sub_eq_add_neg]]

lemma scan_vertical [RainbowAPI] (c : ℝ) (pos : 0 < c) :
    Vertical d (fun z => W (pt (z * c))) := by
  let a : Fin d → ℂ := fun i => -(i.val : ℂ)
  have t := RainbowAPI.vertical h.toBanner a (fun _ => c) (fun x g i => by
    simpa [a] using mul_pos (g i) pos) (inv_pos.mpr (mult_real d))
  rw [Fintype.card_fin] at t
  refine t.display (F := U.up) (fun z hz => ?_)
  rw [show (fun i => a i + z * c) = wave d (pt (z*c)) by ext; simp [a,wave,sub_eq_add_neg,add_comm]]
  exact s _ (fun _ => by simpa using mul_pos hz pos)

omit s h [SeedAPI] in
lemma scan_cont (t : Vertical d (fun z => W (pt (z * ((1 : ℝ) : ℂ))))) :
    ContinuousOn W upper := by
  simp only [Complex.ofReal_one,mul_one] at t
  obtain ⟨_,g⟩ := t.poly
  exact g.continuousOn.comp (s := upper) (f := fun z : Unit → ℂ => z ()) (by fun_prop) (fun _ hz => hz ())

variable [Price.RelationAPI] [PusherAPI] [Price.DiagPeakAPI] [OrchidAPI.{0}] [RectangleAPI.{0}]

omit s in
lemma scan_at (pc : P.Complete) (U : Pusher d T) {z} (hz : z ∈ upper) :
    ∃ Q, Scanned U V z Q ∧ Q.Complete := by
  obtain ⟨_,q⟩ := PusherAPI.desc (U.viable h hz)
  have t : Scanned U V z _ := q.scale (inv_pos.mpr (mult_real d)) 0
  exact ⟨_, t,(t.issue h hz).complete (t.meter h hz) hz pc⟩

variable [RainbowAPI]
omit s h

theorem atlas_of_roots (b : Ready (dims d)) : Atlas d := by
  obtain ⟨r,b⟩ := b
  refine ⟨spread d r,fun A _ P pc => ?_⟩
  obtain ⟨V,h⟩ := b A ⟨P,pc⟩
  obtain ⟨U⟩ := PusherAPI.exists_up d A
  have w (z) : ∃ Q, Q.Complete ∧ (z ∈ upper → Scanned U V z Q) := by
    by_cases hz : z ∈ upper
    · obtain ⟨Q,q,c⟩ := scan_at h pc U hz
      exact ⟨Q,c,fun _ => q⟩
    · obtain ⟨Q,q,c⟩ := scan_at h pc U (z := pt Complex.I) (fun _ => by simp)
      exact ⟨Q,c,fun e => (hz e).elim⟩

  choose W cw scan using w
  have vert := scan_vertical scan h
  exact ⟨W,{
    exact _ := eval_exact ..
    complete := cw
    continuousOn := scan_cont (vert _ one_pos)
    charge := scan_stamp scan h
    issue hz := (scan _ hz).issue h hz
    redeem hz := (scan _ hz).redeem h hz
    meter hz := (scan _ hz).meter h hz
  }, vert⟩

theorem atlas [CurryAPI.{0}] (b : Ready (one 1)) (d) : Atlas d :=
  atlas_of_roots (Ready.of_each (fun _ => b))

end OAI.NumberTheory.Langlands.Probe.Root
