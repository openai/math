module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Center
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Tail
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Independence

/-!
# Temperature slicing: singly extending all ends of the same kind

We compare slices when adding low digits or high digits. Compare the
full comparator difference to the split-by-cut comparator difference.
When adding low, use the chart with second input retained: going from
full difference to split costs a tiny drift of the pad label, covered
by our parcel estimates.

When adding high, keep first input (pad) as kernel. On a *hot* second
input, the high borrow is cheap: the change can be predicted from the
coarse pad and the second input at low entropy cost, using that the
difference is again fair. On a *cold* second input changes to it are
free. Interpolate to get the bound for the intermediate temperature.

Modified (economy): also the varying wire cuts
of StateSpace.Step.Slice.Ends (the coarsening/drift helpers moved
from there), and reuse the parcel-facing estimate for
BandTables.Proof.Lap's single-tail input too on the high side.
Credits also as there.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena Equiv OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit] {A : Arena}

namespace DigitBand

variable {ι : Type} [Finite ι] (t : Therm)
variable (B : DigitBand ι) (c : ι → ℤ)

theorem grow_low (x : A (Labels (B.low c))) :
    grow t (B.low_le c) x = (B.cut c).splice x (A.anchor _ t.u) := by
  suffices ∀ {P M R} (p : B.Parts P M) (q : M.Parts (B.low c) R),
      M = B → R = B.high c →
      p.splice (A.anchor _ t.l) (q.splice x (A.anchor _ t.u)) =
        (B.cut c).splice x (A.anchor _ t.u) by
    refine this (B.cut _) (finish (B.low_le c)) (high_full (vacant_low le_rfl)) ?_
    ext i <;> simp [hi]
    omega
  rintro _ _ _ p q rfl rfl
  exact p.splice_right _ _

theorem grow_high (x : A (Labels (B.high c))) :
    grow t (B.high_le c) x = (B.cut c).splice (A.anchor _ t.l) x := by
  suffices ∀ {P M R} (p : B.Parts P M) (q : M.Parts (B.high c) R),
      M = B.high c → P = B.low c →
      p.splice (A.anchor _ t.l) (q.splice x (A.anchor _ t.u)) =
        (B.cut c).splice (A.anchor _ t.l) x by
    apply this (B.cut _) (finish (B.high_le c))
    all_goals ext i <;> simp [lo]; omega
  rintro _ _ _ p q rfl rfl
  rw [q.splice_left]

end DigitBand

namespace ThermalShift
open Hush

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def tug (X : Type) [AddCommGroup X] : Bool → Perm (X × X)
  | true => firstChart X
  | false => diffChart X

def shim (e : X ≃ Y) (k : Bool) : Perm (X × X) :=
  let E := e.prodCongr e
  (tug X k).trans (E.trans ((tug Y k).symm.trans E.symm))

omit [Digit] in
theorem shim_false (e : X ≃ Y) (x y) :
    shim e false (x,y) = (e.symm (e (x-y) + e y), y) := by
  change (e.symm (e (x-y) + e y),e.symm (e y)) = _
  rw [e.symm_apply_apply]

omit [Digit] in
theorem shim_true (e : X ≃ Y) (x y) :
    shim e true (x,y) = (x,e.symm (e x - e (x-y))) := by
  change (e.symm (e x),e.symm (e x - e (x-y))) = _
  rw [e.symm_apply_apply]

variable [Arena.Facts]

theorem tug_eq (k : Bool) {x y : A X} {l u} (hx : Caps l u x) (hy : Caps l u y) :
    gradeQ (tug X k) (x ⊠ y) = lowOut x y ∧
      gradeK (tug X k) (x ⊠ y) = highOut x y := by
  cases k
  · exact ⟨rfl,rfl⟩
  · exact firstChart_eq (hx.pack hy)

theorem tug_vary [Alphabet X] [Alphabet Y] (e : X ≃ Y) (k : Bool)
    {x : A X} {y : A Y} {t : Therm} (s : t.Span)
    (hx : Caps t.l t.u x) (hy : Caps t.l t.u y)
    {δ ε} (d : dist x (run e.symm y) ≤ δ)
    (fee : toll (x ⊠ A.anchor X s) (shim e k) ≤ ε) :
    dist (lowOut x (A.anchor _ s)) (run e.symm (lowOut y (A.anchor _ s))) ≤ δ + ε ∧
    dist (highOut x (A.anchor _ s)) (run e.symm (highOut y (A.anchor _ s))) ≤ δ + ε := by
  let f := (shim e k).trans (e.prodCongr e)
  have H (a b) : tug Y k (f ((tug X k).symm (a,b))) = (e a,e b) := by
    simp only [f, shim, trans_apply, apply_symm_apply]
    rfl
  have D : dist (run f (x ⊠ A.anchor X s)) (y ⊠ A.anchor Y s) ≤ δ + ε := by
    rw [run_trans, add_comm]
    refine (dist_triangle _ (run (e.prodCongr e) (x ⊠ A.anchor X s)) _).trans ?_
    rw [dist_run]
    refine add_le_add fee ?_
    rw [run_prod, A.run_anchor, dist_pack_right]
    rwa [← dist_run e, undo'] at d
  have a := tug_eq k hx (caps_anchor A s.prop.1 s.prop.2)
  have b := tug_eq k hy (caps_anchor A s.prop.1 s.prop.2)
  constructor
  · rw [← dist_run e, undo', ← a.1, ← b.1, ← gradeQ_run _ _ _ _ _ H]
    exact (dist_gradeQ ..).trans D
  · rw [← dist_run e, undo', ← a.2, ← b.2, ← gradeK_run _ _ _ _ _ H]
    exact (dist_gradeK ..).trans D

theorem sort (X : Type) [AddCommGroup X] [Alphabet X] (r s : ℝ) :
    lowOut (A.anchor X r) (A.anchor X s) = A.anchor X (min r s) ∧
    highOut (A.anchor X r) (A.anchor X s) = A.anchor X (max r s) := by
  have h (r) : Caps r r (A.anchor X r) := caps_anchor A le_rfl le_rfl
  exact ⟨((h _).lowOut (h _)).eq_anchor, ((h _).highOut (h _)).eq_anchor⟩

end

end ThermalShift

namespace StateSpace.Ends

open DigitBand ThermalShift

variable {ι : Type} {B : DigitBand ι}
local notation "E[" c "]" => (DigitBand.Parts.split (DigitBand.cut B c))
local notation "X" => Labels B

lemma coarsen {c d : ι → ℤ} (h : c ≤ d) {x y : X} (e : (E[c] x).2 = (E[c] y).2) :
    (E[d] x).2 = (E[d] y).2 := by
  funext i
  have ho : DigitRing.cut (B.low c i).len (B.high c i).len (x i) =
      DigitRing.cut (B.low c i).len (B.high c i).len (y i) := congrFun e i
  have l : (B.low c i).len ≤ (B.low d i).len := by
    have hh : c i ≤ d i := h i
    simp [Region.len]; omega
  have r : (B.low d i).len - (B.low c i).len + (B.high d i).len ≤ (B.high c i).len := by
    have := (B.cut c i).1
    have := (B.cut d i).1
    omega
  have e' := congrArg (DigitRing.cut ((B.low d i).len - (B.low c i).len) (B.high d i).len) ho
  rw [DigitRing.cut_cut _ _ _ r, DigitRing.cut_cut _ _ _ r, Nat.add_sub_of_le l] at e'
  exact e'

-- seam drift calculation
lemma small {c : ι → ℤ} {k : ℤ} (hc : ∀ i, c i ≤ k) (x y : X) :
    DriftAlong (3 * tick k) ((shim E[c] false (x,y)).1 - x) := by
  let g := (B.cut c).good
  have tr (z : X) : DriftAlong (tick k) (z - g.incl (E[c] z).2) := by
    refine head_drift (coarsen (d := fun _ => k) hc ?_)
    exact (congrArg Prod.snd (E[c].apply_symm_apply (0,(E[c] z).2))).symm
  rw [shim_false]
  have d := (tr (E[c].symm (E[c] (x-y) + E[c] y))).add ((tr (x-y)).add (tr y)).neg
  rw [apply_symm_apply, Prod.snd_add, map_add g.incl] at d
  dsimp only
  convert d using 1
  · ring
  · abel

end StateSpace.Ends

namespace ThermalShift

open Hush
open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {t : Therm}

theorem interpolate {X Y : Type} [Alphabet Y] {x : A X} (s : t.Span) {p : Perm (X × Y)} {r}
    (cold : toll (x ⊠ A.anchor Y t.l) p ≤ r)
    (hot : toll (x ⊠ A.anchor Y t.u) p ≤ r) :
    toll (x ⊠ A.anchor Y s) p ≤ r := by
  have h : (s:ℝ) ∈ Set.Icc t.l t.u := s.prop
  rw [← segment_eq_Icc t.le, segment_eq_image] at h
  obtain ⟨a,ha,ea⟩ := h
  change (1-a) * t.l + a*t.u = s at ea
  let u : unitInterval := ⟨a,ha⟩
  have blend : A.anchor Y s = chord (A.anchor Y t.l) (A.anchor Y t.u) u := by
    apply eq_chord
    all_goals
      apply le_of_eq
      rw [dist_anchor, dist_anchor, dist_comm t.l, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr t.le)]
    · rw [abs_of_nonneg (sub_nonneg.mpr s.prop.1), ← ea]; dsimp [u]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr s.prop.2), ← ea]; dsimp [u]; ring
  rw [toll, blend, ← chord_same x u, ← chord_pack, run_chord]
  refine (dist_chord_le ..).trans ((add_le_add
    (mul_le_mul_of_nonneg_left cold (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left hot ha.1)).trans ?_)
  exact le_of_eq (by ring)

open DigitBand
variable {ι : Type} {B : DigitBand ι}
local notation "X" => Labels B
local notation "E[" k "]" => (DigitBand.Parts.split (DigitBand.cut B (fun _ => k)))

/-- Add labels separately at a cut. -/
def seam (k : ℤ) (x y : X) : X :=
  E[k].symm (E[k] x + E[k] y)

theorem seam_split (k : ℤ) (x y : X) :
    E[k] (seam k x y) = E[k] x + E[k] y := apply_symm_apply ..

theorem seam_drift (k : ℤ) (x y : X) :
    DriftAlong (3 * tick k) (seam k x y - (x+y)) := by
  have d := StateSpace.Ends.small (c := fun _ => k) (fun _ => le_rfl) (x+y) y
  rwa [shim_false, add_sub_cancel_right] at d

variable [Finite ι] [Arena.Facts] [A.FlagInterpolation]

def short (ι : Type) [Finite ι] (m : ℕ) (r δ w : ℝ) : ℝ :=
  2*δ + 4*w*√(hail ι (r / tick (-(m:ℤ))) + hail ι (r / tick m))

variable {m : ℕ} {w δ : ℝ}

theorem via_short (s : t.Span) (hw : t.width ≤ w) (h : radial m ≤ B) {x : A X}
    (hx : ApproximationWitness t x (center h) (head m) δ)
    {Y : Type} [Alphabet Y] (p : Perm (X × Y)) (fix : ∀ a, (p a).2 = a.2)
    {r} (hr : 0 ≤ r) (hr' : r ≤ tick (-(m:ℤ)))
    (tiny : ∀ a, DriftAlong r ((p a).1 - a.1)) :
    toll (x ⊠ A.anchor Y s) p ≤ short ι m r δ w := by
  have bound {Z} {y : A Y} {g : Y → Z}
      (hxy : ApproximationWitness t (x ⊠ y) (center h ∘ Prod.fst) (Prod.map (head m) g) δ) :
      toll (x ⊠ y) p ≤ short ι m r δ w := by
    unfold short
    refine (hxy.pay p (le_trans ?_ ((due_le (Prod.map (head m) g) _).trans
      (hail_center h fair_fst hr hr' tiny)))).trans (by gcongr)
    refine due_mono fun a b e d => ?_
    obtain ⟨u,v⟩ := Prod.mk.inj e
    obtain ⟨j,k⟩ := Prod.mk.inj d
    rw [u] at k
    exact Prod.ext j (Prod.ext (sub_left_inj.mp k)
      (show g (p a).2 = g (p b).2 by rw [fix,fix,v]))
  exact interpolate s (bound hx.cold) (bound hx.hot)

local notation "C[" c "]" => (DigitBand.Parts.split (DigitBand.cut B c))

theorem shim_short_cut (s : t.Span) (hw : t.width ≤ w) (h : radial m ≤ B) {x : A X}
    (hx : ApproximationWitness t x (center h) (head m) δ)
    (c : ι → ℤ) (k : ℤ) (hc : ∀ i, c i ≤ k) (hk : 3 * tick k ≤ tick (-(m:ℤ))) :
    toll (x ⊠ A.anchor X s) (shim C[c] false) ≤ short ι m (3*tick k) δ w := by
  refine via_short s hw h hx _ ?_ (by have := tick_pos k; positivity) hk ?_
  · rintro ⟨x,y⟩; rw [shim_false]
  · exact fun a => StateSpace.Ends.small hc a.1 a.2

theorem shim_short (s : t.Span) (hw : t.width ≤ w) (h : radial m ≤ B) {x : A X}
    (hx : ApproximationWitness t x (center h) (head m) δ)
    (k : ℤ) (hk : 3 * tick k ≤ tick (-(m:ℤ))) :
    toll (x ⊠ A.anchor X s) (shim E[k] false) ≤ short ι m (3*tick k) δ w := by
  exact shim_short_cut s hw h hx _ k (fun _ => le_rfl) hk

def long (ι : Type) [Finite ι] (m : ℕ) (k : ℤ) (δ w : ℝ) : ℝ :=
  2*δ + 4*w*√(hail ι (tick m / tick k) + hail ι (tick m / tick k))

omit [Arena.Facts] [A.FlagInterpolation] in
theorem due_long {Ω Y Z : Type} [Alphabet Ω] (key : Ω → Y) (msg : Ω → Z)
    {f g : Ω → X} (hf : Fair f) (hg : Fair g)
    (close : ∀ a b, key a = key b →
      DriftAlong (tick m) (f a - f b) ∧ DriftAlong (tick m) (g a - g b))
    (k : ℤ) (hk : ↑m ≤ k)
    (know : ∀ a b, key a = key b → head k (f a) = head k (f b) →
      head k (g a) = head k (g b) → msg a = msg b) :
    due key msg ≤ hail ι (tick m / tick k) + hail ι (tick m / tick k) := by
  have h := tick_strict.monotone hk
  exact due_two (hail_predict hf key (tick_pos _).le h (fun _ _ e => (close _ _ e).1))
    (hail_predict hg key (tick_pos _).le h (fun _ _ e => (close _ _ e).2)) know

theorem shim_long_cut (s : t.Span) (hw : t.width ≤ w) {x : A X}
    {Z : Type} [AddCommGroup Z] {f : X → Z}
    (hx : ApproximationWitness t x f (head m) δ) (low : Lower t.l x)
    (c : ι → ℤ) (k : ℤ) (hk : ↑m ≤ k) (hc : ∀ i, k ≤ c i) :
    toll (x ⊠ A.anchor X s) (shim C[c] true) ≤ long ι m k δ w := by
  have d : toll (x ⊠ A.anchor X t.u) (shim C[c] true) ≤ long ι m k δ w := by
    unfold long
    refine (hx.hot.pay _ (due_long _ _ fair_fst (g := fun a => a.1-a.2)
      ((fair (firstChart X)).then fair_fst) ?_ k hk ?_)).trans (by gcongr)
    · intro a b e
      have h := head_drift (Prod.mk.inj e).1
      rw [show a.2 = b.2 from (Prod.mk.inj e).2, sub_sub_sub_cancel_right]
      exact ⟨h,h⟩
    · rintro ⟨a,b⟩ ⟨a',b'⟩ e r u
      obtain ⟨j,l⟩ := Prod.mk.inj e
      change b = b' at l
      subst b'
      simp only [Function.comp_apply, shim_true, sub_self]
      refine Prod.ext rfl (Prod.ext j (congrArg C[c].symm (Prod.ext ?_ ?_)))
      · let f := (B.cut c).good.proj
        change f a - f (a-b) = f a' - f (a'-b)
        simp
      · exact congrArg₂ (· - ·) (StateSpace.Ends.coarsen (c := fun _ => k) hc r)
          (StateSpace.Ends.coarsen (c := fun _ => k) hc u)
  refine interpolate s ?_ d
  rw [toll, (frozen low _ (by rintro ⟨_,_⟩; rw [shim_true])).eq, dist_self]
  exact le_trans dist_nonneg d

theorem shim_long (s : t.Span) (hw : t.width ≤ w) (h : radial m ≤ B) {x : A X}
    (hx : ApproximationWitness t x (center h) (head m) δ) (low : Lower t.l x)
    (k : ℤ) (hk : ↑m ≤ k) :
    toll (x ⊠ A.anchor X s) (shim E[k] true) ≤ long ι m k δ w := by
  exact shim_long_cut s hw hx low _ k hk (fun _ => le_rfl)

end ThermalShift

namespace ThermalShift

open DigitBand Bond

theorem spare (n : ℕ) (hn : 4 ≤ n) :
    3 * tick (-(n:ℤ)) ≤ tick (-((n/2:ℕ):ℤ)) := by
  have h := tick_double (d := -(n:ℤ)+1) (c := -((n/2:ℕ):ℤ)) (by omega)
  linarith [tick_double (d := -(n:ℤ)) (c := -(n:ℤ)+1) (by omega), tick_pos (-(n:ℤ))]

theorem short_decays (ι : Type) [Finite ι] {δ} (hd : Decays δ) (w : ℝ) :
    Decays fun n => short ι (n/2) (3*tick (-(n:ℤ))) (δ n) w := by
  simp only [short, mul_div_assoc]
  exact (hd.const_mul _).add (((((ticks 2 (by decide) (by intro; omega)).const_mul _).hail _).add
    (((ticks 2 (by decide) (by intro; omega)).const_mul _).hail _)).sqrt.const_mul _)

theorem long_decays (ι : Type) [Finite ι] {δ} (hd : Decays δ) (w : ℝ) :
    Decays fun n => long ι (n/2) n (δ n) w :=
  (hd.const_mul _).add ((((ticks 2 (by decide) (by intro; omega)).hail _).add
    ((ticks 2 (by decide) (by intro; omega)).hail _)).sqrt.const_mul _)

section
variable [Arena.Facts]
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem out_pack (x x' : A X) (y y' : A Y) :
    lowOut (x ⊠ y) (x' ⊠ y') = lowOut x x' ⊠ lowOut y y' ∧
    highOut (x ⊠ y) (x' ⊠ y') = highOut x x' ⊠ highOut y y' := by
  let f := prodProdProdComm X X Y Y
  have H (a b) :
      diffChart _ (f ((zipChart (diffChart X) (diffChart Y)).symm (a,b))) =
        (Equiv.refl _ a, Equiv.refl _ b) := by
    simp [zipChart, f, diffChart]
    exact add_sub_cancel_right a b
  have sw : run f ((x ⊠ x') ⊠ y ⊠ y') = (x ⊠ y) ⊠ x' ⊠ y' := by
    state_circuit
    exact ext fun _ => rfl
  unfold lowOut highOut
  rw [← sw, gradeQ_run _ _ _ _ _ H, gradeQ_zip, gradeK_run _ _ _ _ _ H, gradeK_zip]
  constructor <;> exact run_id _

end

open AmbientSpace

variable [AmbientSpace.AmbientFacts] [StateSpace.CoreFacts]
variable [A.FlagInterpolation] [A.Fold] {ι : Type} [Finite ι]
variable {B C : DigitBand ι} {t : Therm}

def view (x : StateSpace A t ι) (s : t.Span) (B : DigitBand ι) :=
  (embed (t.bottom s) (lowOut (x.restrict B) (A.anchor _ s)),
   embed (t.top s) (highOut (x.restrict B) (A.anchor _ s)))

omit [StateSpace.CoreFacts] in
theorem view_iff (x : StateSpace A t ι) (s : t.Span) (h : C ≤ B) (r : ℝ) :
    dist (view x s B) (view x s C) ≤ r ↔
      dist (lowOut (x.restrict B) (A.anchor _ s))
        (grow (t.bottom s) h (lowOut (x.restrict C) (A.anchor _ s))) ≤ r ∧
      dist (highOut (x.restrict B) (A.anchor _ s))
        (grow (t.top s) h (highOut (x.restrict C) (A.anchor _ s))) ≤ r := by
  rw [Prod.dist_eq, max_le_iff]
  unfold view
  rw [← (isometry_embed (t := t.bottom s) B).dist_eq,
      ← (isometry_embed (t := t.top s) B).dist_eq, embed_grow, embed_grow]

variable {a : Bond} {S w : ℝ} {x : StateSpace A t ι}

theorem near_restrict (hx : x.Close a S) {m} (hm : a.Ready S m)
    (h : C ≤ B) (hc : radial m ≤ C) :
    dist (x.restrict B) (grow t h (x.restrict C)) ≤ 2*a.fee m := by
  rw [← restrict_ge_embed]
  exact (dist_restrict B (StateSpace.lives x) (embed_lives _)).trans (StateSpace.close_dist hx hm hc)

variable [Arena.Facts]

theorem cut_high (hw : t.width ≤ w) (hx : x.Close a S) (s : t.Span)
    {m} (hm : a.Ready S m) (k : ℤ) (hk : ↑m ≤ k) (hc : radial m ≤ B.low (fun _ => k)) :
    dist (view x s B) (view x s (B.low (fun _ => k))) ≤
      2*a.fee m + long ι m k (a.fee m) w := by
  have h := B.low_le (fun _ => k)
  have hb := hc.trans h
  have caps := StateSpace.caps_restrict B x
  have d := near_restrict hx hm h hc
  rw [grow_low, Parts.splice] at d
  have fee := shim_long s hw hb (parcel_center hb hx hm) caps.lower k hk
  have r := tug_vary _ true s caps ((StateSpace.caps_restrict _ x).pack (caps_anchor A t.le le_rfl)) d fee
  rw [anchor_prod, (out_pack ..).1, (out_pack ..).2, (sort ..).1, (sort ..).2,
    min_eq_right s.prop.2, max_eq_left s.prop.2] at r
  rw [view_iff _ _ h, grow_low, grow_low]
  exact r

theorem cut_low (hw : t.width ≤ w) (hx : x.Close a S) (s : t.Span)
    {m} (hm : a.Ready S m) (k : ℤ) (hk : 3*tick k ≤ tick (-(m:ℤ)))
    (hc : radial m ≤ B.high (fun _ => k)) :
    dist (view x s B) (view x s (B.high (fun _ => k))) ≤
      2*a.fee m + short ι m (3*tick k) (a.fee m) w := by
  have h := B.high_le (fun _ => k)
  have hb := hc.trans h
  have caps := StateSpace.caps_restrict B x
  have d := near_restrict hx hm h hc
  rw [grow_high, Parts.splice] at d
  have fee := shim_short s hw hb (parcel_center hb hx hm) k hk
  have r := tug_vary _ false s caps ((caps_anchor A le_rfl t.le).pack (StateSpace.caps_restrict _ x)) d fee
  rw [anchor_prod, (out_pack ..).1, (out_pack ..).2, (sort ..).1, (sort ..).2,
    min_eq_left s.prop.1, max_eq_right s.prop.1] at r
  rw [view_iff _ _ h, grow_high, grow_high]
  exact r

end ThermalShift

open ThermalShift

omit [Digit] in
theorem StateSpace.SliceComparison.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts]
    [StateSpace.CoreFacts] : StateSpace.SliceComparison := by
  constructor
  intro _ ι _ w a
  let δ (n) := a.fee (n/2)
  let price (n) := 2*δ n + short ι (n/2) (3*tick (-(n:ℤ))) (δ n) w +
    (2*δ n + long ι (n/2) n (δ n) w)
  have d : Bond.Decays δ := a.decay_fee.half
  have p : Bond.Decays price :=
    ((d.const_mul _).add (short_decays _ d _)).add ((d.const_mul _).add (long_decays _ d _))
  obtain ⟨b,⟨fee,min⟩,wait⟩ :=
    (((p.add p).major.and (Bond.long 4)).and (a.wait 2 (by decide))).exists
  refine ⟨b, ?_⟩
  intro A _ _ t hw S x hx n hn B C hb h s
  have pay {B : DigitBand ι} (hb : radial n ≤ B) :
      dist (view x s B) (view x s (radial n)) ≤ price n := by
    let D := B.high fun _ => -(n:ℤ)
    let cut := fun _ : ι => (n:ℤ)
    have e : D.low cut = radial n := by
      ext i
      all_goals
        obtain ⟨lo,hi⟩ := hb i
        simp [D,cut,radial] at lo hi ⊢
        omega
    have hd : radial (n/2) ≤ D.low cut :=
      e.symm ▸ radial_mono (by omega : n / 2 ≤ n)
    rw [← e]
    refine (dist_triangle _ (view x s D) _).trans (add_le_add
      (cut_low hw hx s (wait hn) _ (spare n (min.trans hn.waited)) (hd.trans (D.low_le cut)))
      (cut_high hw hx s (wait hn) _ (by omega) hd))
  apply (view_iff ..).mp
  exact (dist_triangle_right _ _ _).trans ((add_le_add (pay (hb.trans h)) (pay hb)).trans (fee n))

end OAI.NumberTheory.Transcendence.PeriodBounds
