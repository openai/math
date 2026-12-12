module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Radius
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Change of basis for registers

For matrix g and inverse h, both small, pushing by g acts by lattice
isometry on the 0-1 band. (Even without an upper cap, if desired.)
This step does not require padding or full plate width.

For padded x and wide GL g (inverse h), we characterize transport y = turn g x
by mutual arrows: g from x to y, h from y to x. This gives an isometric
action respecting length differences.

One-way operations (non-GL) still use push and pull. Turn is push truncating
from below by a step; in general for non-GL it need not be padded.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

/-! ## Small GL -/

namespace Register

/-! ### General push and pull -/

section
variable [Finite α] [Finite β]
variable (g : Matrix β α (UltraGerm M.U ℂ))

lemma push_anchor_zero (n : ι → ℕ) :
    push (B := M.toScaledFamily) (n := n) g (anchor _ _ 0) = anchor _ _ 0 :=
  le_antisymm ((arrow_anchor ..).push_le le_rfl) (push_lower ..)

lemma pull_anchor_one (n : ι → ℕ) :
    pull (B := M.toScaledFamily) (n := n) g (anchor _ _ 1) = anchor _ _ 1 :=
  le_antisymm (pull_upper ..) ((arrow_anchor ..).le_pull le_rfl)

lemma length_push_le {x : Register M.toScaledFamily n α} (hx : anchor _ _ 0 ≤ x) :
    (push g x).length ≤ x.length := by
  have := D_push g x (anchor _ _ 0)
  rw [push_anchor_zero, D_of_le hx, D_of_le (push_lower ..), length_anchor, length_anchor] at this
  simpa using this

lemma push_sup (x x' : Register M.toScaledFamily n α) :
    push g (x ⊔ x') = push g x ⊔ push g x' :=
  le_antisymm
    (((arrow_push ..).sup (arrow_push ..)).push_le ((push_lower ..).trans le_sup_left))
    (sup_le (push_mono _ le_sup_left) (push_mono _ le_sup_right))

lemma pull_inf (y y' : Register M.toScaledFamily n β) :
    pull g (y ⊓ y') = pull g y ⊓ pull g y' :=
  le_antisymm
    (le_inf (pull_mono _ inf_le_left) (pull_mono _ inf_le_right))
    (((arrow_pull ..).inf (arrow_pull ..)).le_pull (inf_le_left.trans (pull_upper ..)))

lemma push_neg (x : Register M.toScaledFamily n α) : push (-g) x = push g x :=
  le_antisymm
    ((arrow_push ..).neg.push_le (push_lower ..))
    ((arrow_neg_iff.mp (arrow_push ..)).push_le (push_lower ..))

lemma pull_neg (y : Register M.toScaledFamily n β) : pull (-g) y = pull g y :=
  le_antisymm
    ((arrow_neg_iff.mp (arrow_pull ..)).le_pull (pull_upper ..))
    ((arrow_pull ..).neg.le_pull (pull_upper ..))

lemma Maxwell.push {x : Register M.toScaledFamily n α} {g : Matrix β α (UltraGerm M.U ℂ)}
    (hx : Maxwell M x) (hg : M.Small g) :
    Maxwell M (push g x) := by
  intro z hz d
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  classical
  rw [arrow_from_push hg hz.smul_one (push_lower ..)]
  simpa only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using
    (arrow_push ..).mul (hx z hz) hg hz.smul_one

lemma Maxwell.pull {y : Register M.toScaledFamily n β} {g : Matrix β α (UltraGerm M.U ℂ)}
    (hy : Maxwell M y) (hg : M.Small g) :
    Maxwell M (pull g y) := by
  intro z hz d
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  classical
  rw [arrow_to_pull hg hz.smul_one (pull_upper ..)]
  simpa only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using
    (hy z hz).mul (arrow_pull ..) hz.smul_one hg

end

/-! ### Small GL -/

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.SmallGL g h)
include e
variable {x x' : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}

lemma push_push (hx : anchor _ _ 0 ≤ x) : push h (push g x) = x := by
  rw [← push_mul e.bwd e.fwd, e.left, push_one hx]

lemma arrow_push_inv (hx : anchor _ _ 0 ≤ x) : Arrow h (push g x) x := by
  simpa only [push_push e hx] using arrow_push h (push g x)

lemma le_push (hx : anchor _ _ 0 ≤ x) :
    y ≤ push g x ↔ Arrow h y x :=
  ⟨fun h => (arrow_push_inv e hx).weaken h le_rfl,
    fun a => by simpa only [e.right, arrow_one] using (arrow_push ..).mul a e.fwd e.bwd⟩

lemma push_eq_iff (hx : anchor _ _ 0 ≤ x) (hy : anchor _ _ 0 ≤ y) :
    push g x = y ↔ Arrow g x y ∧ Arrow h y x :=
  le_antisymm_iff.trans (and_congr (push_le hy) (le_push e hx))

lemma push_le_push (hx' : anchor _ _ 0 ≤ x') :
    push g x ≤ push g x' ↔ x ≤ x' := by
  rw [le_push e hx', arrow_from_push e.fwd e.bwd hx', e.left, arrow_one]

lemma push_inj (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') :
    push g x = push g x' ↔ x = x' :=
  ⟨fun E => by rw [← push_push e hx, ← push_push e hx', E], congrArg _⟩

lemma push_eq_pull (hx : Band 0 1 x) : push g x = pull h x :=
  le_antisymm
    ((arrow_push_inv e hx.lower).le_pull (band_push g hx).upper)
    ((le_push e hx.lower).mpr (arrow_pull ..))

lemma pull_pull (hx : x ≤ anchor _ _ 1) : pull g (pull h x) = x := by
  rw [← pull_mul e.bwd e.fwd, e.left, pull_one hx]

lemma D_push_eq (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') :
    D (push g x) (push g x') = D x x' := by
  refine le_antisymm (D_push ..) ?_
  simpa only [push_push e hx, push_push e hx'] using D_push h (push g x) (push g x')

lemma length_push (hx : anchor _ _ 0 ≤ x) : (push g x).length = x.length :=
  le_antisymm (length_push_le g hx) (by
    simpa only [push_push e hx] using length_push_le h (push_lower g x))

lemma push_inf (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') :
    push g (x ⊓ x') = push g x ⊓ push g x' :=
  (push_eq_iff e (le_inf hx hx') (le_inf (push_lower ..) (push_lower ..))).mpr
    ⟨(arrow_push ..).inf (arrow_push ..),
      (arrow_push_inv e hx).inf (arrow_push_inv e hx')⟩

lemma push_geo (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') (t) :
    push g (x.geo x' t) = (push g x).geo (push g x') t := by
  rw [push_eq_iff e
    ((geo_self _ t).symm.le.trans (geo_mono hx hx' t))
    ((geo_self _ t).symm.le.trans (geo_mono (push_lower ..) (push_lower ..) t))]
  exact ⟨(arrow_push ..).geo (arrow_push ..) _,
    (arrow_push_inv e hx).geo (arrow_push_inv e hx') _⟩

lemma push_anchor (n : ι → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    push (B := M.toScaledFamily) (n := n) g (anchor _ _ t) = anchor _ _ t :=
  (push_eq_iff e (anchor_mono ht) (anchor_mono ht)).mpr
    ⟨arrow_anchor .., arrow_anchor ..⟩

lemma push_step (n s : ι → ℕ) :
    push g (step M.toScaledFamily n α s) = step M.toScaledFamily n β s :=
  (push_eq_iff e (band_step ..).lower (band_step ..).lower).mpr
    ⟨arrow_step_self M n s e.fwd, arrow_step_self M n s e.bwd⟩

lemma maxwell_push_iff (hx : anchor _ _ 0 ≤ x) :
    Maxwell M (push g x) ↔ Maxwell M x :=
  ⟨fun h => push_push e hx ▸ h.push e.bwd, fun h => h.push e.fwd⟩

lemma arrow_from_push_gl [Finite γ] {z : Register M.toScaledFamily n γ} {p : Matrix γ β (UltraGerm M.U ℂ)}
    (hx : anchor _ _ 0 ≤ x) (hp : M.Small p) :
    Arrow p (push g x) z ↔ Arrow (p * g) x z :=
  ⟨fun a => a.mul (arrow_push ..) hp e.fwd,
    fun a => by simpa only [Matrix.mul_assoc, e.right, Matrix.mul_one]
      using a.mul (arrow_push_inv e hx) (hp.mul e.fwd) e.bwd⟩

lemma arrow_to_push [Finite γ] {z : Register M.toScaledFamily n γ} {p : Matrix β γ (UltraGerm M.U ℂ)}
    (hx : anchor _ _ 0 ≤ x) (hp : M.Small p) :
    Arrow p z (push g x) ↔ Arrow (h * p) z x :=
  ⟨fun a => (arrow_push_inv e hx).mul a e.bwd hp,
    fun a => by simpa only [← Matrix.mul_assoc, e.right, Matrix.one_mul]
      using (arrow_push ..).mul a e.fwd (e.bwd.mul hp)⟩

end Register

namespace FullRegister

open Register

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}

variable {x : FullRegister M α}

lemma push_marker (e : M.SmallGL g h) :
    push g (marker M α) = marker M β :=
  push_step e _ _

lemma Boxed.push {d} (hx : Boxed d x) (e : M.SmallGL g h) :
    Boxed d (push g x) :=
  ⟨(push_step e _ _).symm.le.trans (push_mono g hx.1),
    (push_mono g hx.2).trans (push_step e _ _).le⟩

lemma Tight.push (hx : Tight x) (e : M.SmallGL g h) :
    Tight (push g x) :=
  let ⟨d,hd,h⟩ := hx
  ⟨d,hd,h.push e⟩

lemma Padded.push (hx : Padded x) (e : M.SmallGL g h) :
    Padded (push g x) :=
  let ⟨d,hd,h⟩ := hx
  ⟨d,hd,h.push e⟩

lemma turn_eq_push (e : M.SmallGL g h) (hx : Padded x) :
    turn g x = push g x :=
  sup_eq_left.mpr (hx.push e).half.1

end FullRegister
/-! ## Wide GL -/

namespace FullRegister

open Register Growth.LimitState

section

variable [Finite α] [Finite β]
variable {g : Matrix β α (UltraGerm M.U ℂ)}
variable {x x' : FullRegister M α} {y : FullRegister M β}

omit [DigitScale.Facts] in
lemma step_le_turn (g : Matrix β α (UltraGerm M.U ℂ)) (x : FullRegister M α) :
    step M.toScaledFamily M.width β (M.N + M.half) ≤ turn g x := le_sup_right

lemma arrow_turn (g : Matrix β α (UltraGerm M.U ℂ)) (x : FullRegister M α) :
    Arrow g x (turn g x) :=
  (arrow_push ..).weaken le_rfl le_sup_left

lemma turn_le (hy : Padded y) : turn g x ≤ y ↔ Arrow g x y := by
  rw [turn, sup_le_iff, and_iff_left hy.half.1, push_le hy.band.lower]

lemma turn_one [DecidableEq α] (hx : Padded x) : turn 1 x = x :=
  le_antisymm ((turn_le hx).mpr (.one _)) (arrow_one.mp (arrow_turn ..))

variable (g)

lemma turn_mono (hx : x ≤ x') : turn g x ≤ turn g x' :=
  sup_le_sup (push_mono _ hx) le_rfl

lemma D_turn_le (x x' : FullRegister M α) : D (turn g x) (turn g x') ≤ D x x' :=
  (D_sup_right ..).trans (D_push ..)

lemma band_turn (hx : Band 0 1 x) : Band 0 1 (turn g x) :=
  (band_push g hx).sup (band_step ..)

lemma conj_turn (x : FullRegister M α) :
    conj (turn g x) = turn (g.map (germConj M.U)) (conj x) := by
  rw [turn, turn, conj_sup, conj_push, conj_step]

lemma turn_sup (x x' : FullRegister M α) :
    turn g (x ⊔ x') = turn g x ⊔ turn g x' := by
  rw [turn, push_sup, turn, turn, sup_sup_sup_comm (push _ _)
    (step ..) (push _ _) (step ..), sup_idem]

lemma turn_neg (x : FullRegister M α) : turn (-g) x = turn g x := by
  rw [turn, push_neg, turn]

variable {g}
variable {d c : ι → ℕ}

lemma boxed_add (M : DigitScale ι) (α : Type) [Finite α] (d) :
    Boxed (M := M) d (step M.toScaledFamily M.width α (M.N + d)) :=
  boxed_step (.of_forall fun _ => (Nat.sub_le ..).trans (Nat.le_add_right ..))
    (.of_forall fun _ => le_rfl)

lemma boxed_sub (M : DigitScale ι) (α : Type) [Finite α] (d) :
    Boxed (M := M) d (step M.toScaledFamily M.width α (M.N - d)) :=
  boxed_step (.of_forall fun _ => le_rfl)
    (.of_forall fun _ => (Nat.sub_le ..).trans (Nat.le_add_right ..))

lemma padded_add (α : Type) [Finite α] (hd : M.Fringe d) :
    Padded (M := M) (step M.toScaledFamily M.width α (M.N + d)) :=
  ⟨d,hd,boxed_add ..⟩

lemma padded_sub (α : Type) [Finite α] (hd : M.Fringe d) :
    Padded (M := M) (step M.toScaledFamily M.width α (M.N - d)) :=
  ⟨d,hd,boxed_sub ..⟩

lemma step_arrow_in (hy : Boxed d y) (hg : M.Reach c g) :
    Arrow g (step M.toScaledFamily M.width α (M.N + (d+c))) y :=
  Arrow.weaken (hg.arrow_step _ (.of_forall fun _ => (Nat.add_assoc ..).le)) le_rfl hy.1

lemma step_arrow_out (hx : Boxed d x) (hg : M.Reach c g) (hdc : M.Fringe (d+c)) :
    Arrow g x (step M.toScaledFamily M.width β (M.N - (d+c))) := by
  refine Arrow.weaken (hg.arrow_step _ (hdc.le_N.mono fun i hi => ?_)) hx.2 le_rfl
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  omega

lemma arrow_lower (hg : M.Wide g) (hy : Padded y) :
    Arrow g (step M.toScaledFamily M.width α (M.N + M.half)) y :=
  let ⟨_,hd,hy⟩ := hy
  let ⟨_,hc,r⟩ := hg.reach
  (step_arrow_in hy r).weaken (padded_add α (hd.add hc)).half.1 le_rfl

lemma arrow_upper (hg : M.Wide g) (hx : Padded x) :
    Arrow g x (step M.toScaledFamily M.width β (M.N - M.half)) :=
  let ⟨_,hd,hx⟩ := hx
  let ⟨_,hc,r⟩ := hg.reach
  (step_arrow_out hx r (hd.add hc)).weaken le_rfl (padded_sub β (hd.add hc)).half.2

end

section
variable [Finite α] [Fintype β] [Finite γ]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
variable {x : FullRegister M α} {z : FullRegister M γ}

lemma arrow_from_turn (hg : M.Wide g) (hh : M.Wide h)
    (hx : Padded x) (hz : Padded z) :
    Arrow h (turn g x) z ↔ Arrow (h * g) x z := by
  refine ⟨fun a => a.mul_wide (arrow_turn ..) hh hg hx hz, fun a => ?_⟩
  exact map_to_sup.mpr
    ⟨(map_to_back (M.quasi_q ..)).mpr
      ⟨(map_anchor (M.quasi_q ..) 0).mono_left hz.band.lower,
        (arrow_mul_wide_iff hh hg hx.half.2 hz.half.1).mp a⟩,
      (arrow_lower hh hz).map⟩

end

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.WideGL g h)
include e
variable {x x' : FullRegister M α} {y : FullRegister M β}

lemma arrow_turn_inv (hx : Padded x) : Arrow h (turn g x) x := by
  rw [arrow_from_turn e.fwd e.bwd hx hx, e.left, arrow_one]

lemma le_turn (hx : Padded x) (hy : Padded y) :
    y ≤ turn g x ↔ Arrow h y x := by
  refine ⟨fun h => (arrow_turn_inv e hx).weaken h le_rfl, fun a => ?_⟩
  rw [← arrow_one, ← e.right,
    arrow_mul_wide_iff e.fwd e.bwd hy.half.2 (step_le_turn ..)]
  exact a.map.comp (arrow_turn ..).map

/-- Characterization by mutual arrows. -/
lemma turn_eq_iff (hx : Padded x) (hy : Padded y) :
    turn g x = y ↔ Arrow g x y ∧ Arrow h y x :=
  le_antisymm_iff.trans (and_congr (turn_le hy) (le_turn e hx hy))

omit e in
lemma Boxed.turn {d c} (hx : Boxed d x) (hd : M.Fringe d)
    (e : M.WideGL g h) (hc : M.Fringe c)
    (rg : M.Reach c g) (rh : M.Reach c h) :
    Boxed (d+c) (turn g x) :=
  ⟨(le_turn e ⟨d,hd,hx⟩ (padded_add β (hd.add hc))).mpr (step_arrow_in hx rh),
    (turn_le (padded_sub β (hd.add hc))).mpr (step_arrow_out hx rg (hd.add hc))⟩

omit e in
lemma Padded.turn (hx : Padded x) (e : M.WideGL g h) : Padded (turn g x) :=
  let ⟨d,hd,hx⟩ := hx
  let ⟨a,ha,rg⟩ := DigitScale.Wide.reach e.fwd
  let ⟨b,hb,rh⟩ := DigitScale.Wide.reach e.bwd
  ⟨d+(a+b), hd.add (ha.add hb), hx.turn hd e (ha.add hb)
    (rg.mono (.of_forall fun _ => Nat.le_add_right ..))
    (rh.mono (.of_forall fun _ => Nat.le_add_left ..))⟩

omit e in
lemma Tight.turn (hx : Tight x) (e : M.SlimGL g h) : Tight (turn g x) :=
  let ⟨d,hd,hx⟩ := hx
  let ⟨a,ha,rg⟩ := DigitScale.Slim.reach e.fwd
  let ⟨b,hb,rh⟩ := DigitScale.Slim.reach e.bwd
  ⟨d+(a+b), hd.add (ha.add hb), hx.turn hd.fringe e.wide (ha.add hb).fringe
    (rg.mono (.of_forall fun _ => Nat.le_add_right ..))
    (rh.mono (.of_forall fun _ => Nat.le_add_left ..))⟩

/-! ### Action -/

lemma turn_turn (hx : Padded x) : turn h (turn g x) = x :=
  (turn_eq_iff e.symm (hx.turn e) hx).mpr ⟨arrow_turn_inv e hx, arrow_turn ..⟩

lemma turn_inj (hx : Padded x) (hx' : Padded x') :
    turn g x = turn g x' ↔ x = x' :=
  ⟨fun E => by rw [← turn_turn e hx, ← turn_turn e hx', E], congrArg _⟩

lemma turn_mul [Fintype γ] [DecidableEq γ]
    {p : Matrix α γ (UltraGerm M.U ℂ)} {q : Matrix γ α (UltraGerm M.U ℂ)}
    (e' : M.WideGL p q) {z : FullRegister M γ} (hz : Padded z) :
    turn (g * p) z = turn g (turn p z) :=
  let hp := hz.turn e'
  let hg := hp.turn e
  (turn_eq_iff (e.mul e') hz hg).mpr
    ⟨(arrow_turn ..).mul_wide (arrow_turn ..) e.fwd e'.fwd hz hg,
      (arrow_turn_inv e' hz).mul_wide (arrow_turn_inv e hp) e'.bwd e.bwd hg hz⟩

lemma arrow_to_turn [Finite γ]
    {p : Matrix β γ (UltraGerm M.U ℂ)} (hp : M.Wide p)
    {z : FullRegister M γ} (hz : Padded z) (hx : Padded x) :
    Arrow p z (turn g x) ↔ Arrow (h * p) z x :=
  ⟨fun a => (arrow_turn_inv e hx).mul_wide a e.bwd hp hz hx,
    fun a => by
      simpa only [← Matrix.mul_assoc, e.right, Matrix.one_mul] using
        (arrow_turn ..).mul_wide a e.fwd (e.bwd.mul hp) hz (hx.turn e)⟩

lemma turn_le_turn (hx : Padded x) (hx' : Padded x') :
    turn g x ≤ turn g x' ↔ x ≤ x' := by
  rw [turn_le (hx'.turn e), arrow_to_turn e e.fwd hx hx', e.left, arrow_one]

lemma turn_inf (hx : Padded x) (hx' : Padded x') :
    turn g (x ⊓ x') = turn g x ⊓ turn g x' :=
  (turn_eq_iff e (hx.inf hx') ((hx.turn e).inf (hx'.turn e))).mpr
    ⟨(arrow_turn ..).inf (arrow_turn ..),
      (arrow_turn_inv e hx).inf (arrow_turn_inv e hx')⟩

lemma turn_geo (hx : Padded x) (hx' : Padded x') (t) :
    turn g (x.geo x' t) = (turn g x).geo (turn g x') t :=
  (turn_eq_iff e (hx.geo hx' t) ((hx.turn e).geo (hx'.turn e) t)).mpr
    ⟨(arrow_turn ..).geo (arrow_turn ..) _,
      (arrow_turn_inv e hx).geo (arrow_turn_inv e hx') _⟩

lemma D_turn (hx : Padded x) (hx' : Padded x') :
    D (turn g x) (turn g x') = D x x' :=
  le_antisymm (D_turn_le ..)
    (by simpa only [turn_turn e hx, turn_turn e hx'] using D_turn_le h (turn g x) (turn g x'))

lemma length_turn_sub (hx : Padded x) (hx' : Padded x') :
    (turn g x).length - (turn g x').length = x.length - x'.length := by
  rw [← D_sub, D_turn e hx hx', D_turn e hx' hx, D_sub]

end FullRegister

lemma Register.Maxwell.turn
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
    {x : FullRegister M α} (hm : Maxwell M x) (hx : x.Padded)
    (e : M.WideGL g h) : Maxwell M (FullRegister.turn g x) := by
  rw [maxwell_iff]
  intro z hz
  rw [FullRegister.arrow_from_turn e.fwd (DigitScale.Small.wide hz.smul_one) hx (hx.turn e)]
  simpa only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using
    (FullRegister.arrow_turn ..).mul_wide (hm z hz) e.fwd (DigitScale.Small.wide hz.smul_one) hx (hx.turn e)

/-! ### Scalar bounds -/

namespace DigitScale

omit [StateSpace.Facts] [Facts]

lemma Slack.dyGL (α : Type) [Fintype α] [DecidableEq α] {d} (h : M.Slack d) :
    M.SlimGL (M.dy d • (1 : Matrix α α (UltraGerm M.U ℂ))) ((M.dy d)⁻¹ • 1) :=
  ⟨InversePair.one.smul (mul_inv_cancel₀ (M.dy_ne_zero d)),
    h.dy.smul_one, (M.sub_inv_dy _ d).toMild.smul_one⟩

lemma Fringe.dyGL (α : Type) [Fintype α] [DecidableEq α] {d} (h : M.Fringe d) :
    M.WideGL (M.dy d • (1 : Matrix α α (UltraGerm M.U ℂ))) ((M.dy d)⁻¹ • 1) :=
  ⟨InversePair.one.smul (mul_inv_cancel₀ (M.dy_ne_zero d)),
    h.dy.smul_one, (M.sub_inv_dy _ d).smul_one⟩

end DigitScale

namespace FullRegister

open Register

variable [Fintype α] [DecidableEq α]
variable {x y : FullRegister M α}

lemma boxed_frame {d} (hd : M.Fringe d) (hx : Boxed d x) (hy : Boxed d y) :
    turn ((M.dy (d+d))⁻¹ • 1) x ≤ y ∧ y ≤ turn (M.dy (d+d) • 1) x := by
  have px : Padded x := ⟨d,hd,hx⟩
  have py : Padded y := ⟨d,hd,hy⟩
  rw [turn_le py, le_turn ((hd.add hd).dyGL _) px py]
  refine ⟨arrow_boxed hx hy hd.le_N ?_, arrow_boxed hy hx hd.le_N ?_⟩ <;>
    rw [smul_smul, mul_inv_cancel₀ (M.dy_ne_zero _), one_smul] <;>
    exact .sub_one

lemma frame (hx : Tight x) (hy : Tight y) :
    ∃ z w : UltraGerm M.U ℂ, M.SlimGL (z • (1 : Matrix α α (UltraGerm M.U ℂ))) (w • 1) ∧
      turn (z • 1) x ≤ y ∧ y ≤ turn (w • 1) x ∧
      turn (z • 1) x ≤ x ∧ x ≤ turn (w • 1) x :=
  let ⟨_,hd,hx,hy⟩ := hx.common hy
  let ⟨a,b⟩ := boxed_frame hd.fringe hx hy
  ⟨_,_, ((hd.add hd).dyGL α).symm, a, b, boxed_frame hd.fringe hx hx⟩

end FullRegister

/-! ## Squared distances -/

namespace Register

section
variable [Finite α] [Finite β]

lemma sq_strip (s : α → ι → ℕ) (b : ι → ℕ) (x x' : Register M.toScaledFamily n α) :
    sq (strip s b x) (strip s b x') ≤ sq x x' :=
  sq_forward (M.quasi_slice ..) _ _ _

lemma sq_push (g : Matrix β α (UltraGerm M.U ℂ)) (x x' : Register M.toScaledFamily n α) :
    sq (push g x) (push g x') ≤ sq x x' :=
  sq_back (M.quasi_q ..) _ _ _

lemma sq_pull (g : Matrix β α (UltraGerm M.U ℂ)) (y y' : Register M.toScaledFamily n β) :
    sq (pull g y) (pull g y') ≤ sq y y' :=
  sq_forward (M.quasi_q ..) _ _ _

end

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.SmallGL g h)
include e
variable {x x' : Register M.toScaledFamily n α}

lemma sq_push_eq (hx : anchor _ _ 0 ≤ x) (hx' : anchor _ _ 0 ≤ x') :
    sq (push g x) (push g x') = sq x x' :=
  le_antisymm (sq_push ..) (by
    simpa only [push_push e hx, push_push e hx'] using sq_push h (push g x) (push g x'))

end Register

namespace FullRegister

open Register

lemma sq_turn_le [Finite α] [Finite β] (g : Matrix β α (UltraGerm M.U ℂ)) (x x' : FullRegister M α) :
    sq (turn g x) (turn g x') ≤ sq x x' :=
  (sq_sup_left ..).trans (sq_push ..)

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
variable (e : M.WideGL g h)
include e
variable {x x' : FullRegister M α}

lemma sq_turn (hx : Padded x) (hx' : Padded x') :
    sq (turn g x) (turn g x') = sq x x' :=
  le_antisymm (sq_turn_le ..) (by
    simpa only [turn_turn e hx, turn_turn e hx'] using sq_turn_le h (turn g x) (turn g x'))

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
