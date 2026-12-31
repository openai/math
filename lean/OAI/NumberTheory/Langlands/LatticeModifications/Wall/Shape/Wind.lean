module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Baton.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Asphalt

@[expose] public section
noncomputable section

/-!
# Wing as the space of clipped actors

A wing parameterizes exactly actors whose outgoing blocks have
no increment digits past the precision.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape.Increment
open Profile Baton
open Gauge (trunc)

section
variable {p n : ℕ} [Fact p.Prime] {E A : Type} [CommRing A] {l : ℕ}

def Rema (g : GaugeW p n E A) := Gauge.matrix g - 1

def Short (l : ℕ) : Restriction p A :=
  fun g => ∀ e i j d, l ≤ d → (Rema g e i j).coeff d = 0

lemma rem_trunc (g : GaugeW p n E A) (m : ℕ∞) :
    MatFamily.map JetRing.of (Rema g) = Gauge.matrix (trunc m g) - 1 := by
  rw [Rema,map_sub,map_one]; rfl

lemma Short.ext {g h : GaugeW p n E A} (hg : Short l g) (hh : Short l h)
    (e : trunc l g = trunc l h) : g = h := by
  have em : MatFamily.map (JetRing.of (l:=l)) (Rema g) =
      MatFamily.map JetRing.of (Rema h) := by rw [rem_trunc, rem_trunc, e]
  have H : Rema g = Rema h := by
    ext a i j d
    by_cases hd : d < l
    · exact (JetRing.of_eq_iff ..).mp (congrArg (fun z => z a i j) em) d (by simpa using hd)
    · rw [hg a i j d (by omega),hh a i j d (by omega)]
  exact Gauge.matrix_injective (sub_left_inj.mp H)

lemma shorten [ZeroCast A p] (g : GaugeW p n E A) (hl : 0 < l) :
    ∃ h, Short l h ∧ trunc l g = trunc l h := by
  let r := Gauge.matrix (trunc l g)
  let z : MatFamily n E (WittVector p A) := fun a => ((r-1) a).map JetRing.out
  have e : MatFamily.map JetRing.of (z + 1) = r := by
    rw [map_add,map_one,← eq_sub_iff_add_eq]
    exact funext fun _ => Matrix.ext fun _ _ => JetRing.of_out _
  have hz (a) : IsUnit ((z+1) a) := by
    rw [←JetRing.matrix_isUnit_of_iff (show (0:ℕ∞)<l by simpa using hl)]
    change IsUnit ((MatFamily.map _ (z+1)) a)
    rw [e]; exact ((trunc l g) a).isUnit
  let h : GaugeW p n E A := fun a => (hz a).unit
  refine ⟨h,?_,Gauge.matrix_injective e.symm⟩
  have hr : Rema h = z := add_sub_cancel_right _ _
  unfold Short
  rw [hr]
  intro a i j d hd
  simp [z, JetRing.out_coeff, not_lt.mpr hd]

lemma upper_zero [ZeroCast A p] {s : Step n E} {u : s.Edge (p : WittVector p A)}
    {e i j} (hi : s.High e i) (hj : ¬s.High e j) :
    (Rema (Step.Edge.src u) e i j).coeff 0 = 0 := by
  have h := ((s.across_iff_entries).mp u.across e i j).1
  rw [ite_eq_left hi,ite_eq_right hj,mul_one] at h
  change WittVector.constantCoeff (Gauge.matrix (Step.Edge.src u) e i j -
    (1 : Matrix (Fin n) (Fin n) (WittVector p A)) i j) = 0
  rw [Matrix.one_apply_ne (by rintro rfl; contradiction),sub_zero,←h,
    map_mul,map_natCast,ZeroCast.eq_zero,zero_mul]

end

variable {R : Roster} {S : Shape R} {l : ℕ}
  {A : Type} [CommRing A] [PerfectRing A R.p]

lemma rema_roll {v : S.Full l → A} (h : Good v) (b : S.Block) (e i j) :
    Rema ((roll h).block b) e i j = raw v ⟨b,e,i,j⟩ := by
  rw [Rema,matrix_block_roll,add_sub_cancel_left]; rfl

lemma short_roll {v : S.Full l → A} (h : Good v) (b : S.Block) :
    Short l ((roll h).block b) := by
  intro e i j d hd
  have hp : R.p ≠ 0 := (Fact.out : R.p.Prime).ne_zero
  rw [rema_roll,← WittVector.digit_pow,digit_raw,dite_eq_right (not_lt.mpr hd),
    zero_pow (pow_ne_zero _ hp)]

variable [ZeroCast A R.p] [NeZero l]

lemma clipped_crew {v : S.Wing l → A} (h : Good (pad v)) (i) :
    Clipped (Short l) (crew h i) := by
  have e := outgoing_crew h i
  constructor
  · intro j
    change Short l ((Actors.outgoing (crew h i)).before j)
    rw [e]; exact short_roll h (.inl ⟨i,j⟩)
  · exact short_roll h (.inr i)

lemma crew_inj {v w : S.Wing l → A} (h : Good (pad v)) (k : Good (pad w))
    (e : crew h = crew k) : v = w := by
  have g : roll h = roll k := by
    funext i
    rw [← outgoing_crew, ← outgoing_crew,e]
  have f := turn_injective (a₁ := ⟨_,h⟩) (a₂ := ⟨_,k⟩) (congrArg (Matrices.map JetRing.of) g)
  funext i
  simpa only [pad,dite_eq_right i.2] using congrArg (fun z => z.1 i.1) f

lemma crew_surj (a : (i : R.I) → (S.profile i).Baton R.p A)
    (hc : ∀ i, Clipped (Short l) (a i)) :
    ∃ v : S.Wing l → A, ∃ h : Good (pad v), crew h = a := by
  let x : S.Matrices (WittVector R.p A) := fun i => Actors.outgoing (a i)
  have hx (b) : Short l (x.block b) := by
    cases b with
    | inl b => exact (hc b.1).1 b.2
    | inr i => exact (hc i).2
  obtain ⟨⟨w,h⟩,e⟩ := turn_surjective (l:=l) (Matrices.map JetRing.of x)
  change Matrices.map _ (roll h) = _ at e
  have z : roll h = x := by
    refine Matrices.ext_block fun b => (short_roll h b).ext (hx b) ?_
    unfold trunc
    rw [← Matrices.block_map,e,Matrices.block_map]
  have d (u : S.Full l) (hu : u.1.Divided ∧ u.2.val = 0) : w u = 0 := by
    rcases u with ⟨⟨b,e,i,j⟩,k⟩
    have hk : k = 0 := Fin.ext hu.2
    subst k
    cases b with
    | inr => exact False.elim hu.1
    | inl p =>
      have t : (Rema (x.block (.inl p)) e i j).coeff 0 = 0 :=
        upper_zero (u := (a p.1).edge p.2) hu.1.1 hu.1.2
      rw [← z,rema_roll,←WittVector.digit_zero_eq,digit_raw,dite_eq_left (NeZero.pos l)] at t
      exact t
  let v : S.Wing l → A := fun i => w i.1
  have hw : pad v = w := by
    funext u
    unfold pad
    split
    · exact (d _ ‹_›).symm
    · rfl
  have hv : Good (pad v) := hw.symm ▸ h
  refine ⟨v,hv,funext fun i => outgoing_injective ?_⟩
  rw [outgoing_crew,roll_congr hw _ h,z]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment

/-!
# Fibers with prescribed input

The starting gauge (`g`) and lower part of the closing gauge (`h`) may be
independent. The clipped actor is determined by wing coordinates.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape

open Langlands

open Profile Increment
open Gauge (trunc)

variable {R : Roster} {S : Shape R} {A : R.Alg} {l : ℕ} [NeZero l]

def backwind (g : Pilot R A) (x : S.FullMat A) (v : S.loft l A) : S.FullMat A :=
  fun i => (Baton.received (crew v.2 i) (g i))⁻¹ * x i * Actors.outgoing (crew v.2 i)

variable {x y : S.FullMat A} {g h : Pilot R A} {v w : S.loft l A}

lemma sends_backwind (v : S.loft l A) (i) :
    Baton.Sends ⊤ (backwind g x v i) (x i) (g i) (crew v.2 i) := by
  rw [Baton.sends_exact,backwind, ← mul_assoc, mul_inv_cancel_left]

lemma backwind_inj (e : jet l (backwind g x v) = jet l (backwind g x w)) :
    v = w := by
  refine Subtype.ext (crew_inj v.2 w.2 (funext fun i => ?_))
  exact (((sends_backwind v i).mono le_top).congr (congrFun e i) rfl).clip_unique
    ((sends_backwind w i).mono le_top) (Short l) Short.ext
    (clipped_crew v.2 i) (clipped_crew w.2 i)

def HasClose (m : ℕ∞) (v : S.loft l A) (h : Pilot R A) : Prop :=
  ∀ i, trunc m (crew v.2 i).close = trunc m (h i)

lemma HasClose.aligned {m : ℕ∞} (e : HasClose m v h) :
    Aligned m (backwind g x v) x g h :=
  Aligns.aligned ⟨sends_backwind v,e⟩

lemma Aligned.backwind {m : ℕ∞} (e : Aligned m y x g h) (hl : S.throttle m ≤ l) :
    ∃ v : S.loft l A, HasClose m v h ∧ jet l (backwind g x v) = jet l y := by
  obtain ⟨a,ha⟩ := e.exists
  choose b hb hc he using fun i => ((ha.sends i).mono le_top).solve
    ((S.loss_le _ i).trans hl) le_rfl (Short l) (fun _ => shorten _ (NeZero.pos l))
  obtain ⟨v,hv,rfl⟩ := crew_surj b hc
  refine ⟨⟨v,hv⟩,fun i => (congrArg Actors.close (he i)).symm.trans (ha.final i), ?_⟩
  funext i
  have t := ((sends_backwind (x:=x) (g:=g) ⟨v,hv⟩ i).mono le_top).trans (hb i).symm
  rw [map_mul,map_mul] at t
  exact mul_left_cancel t

lemma backwind_one (x : S.FullMat A) (v : S.loft l A) :
    backwind 1 x v = fly l 1 x v.2 := by
  funext i
  erw [backwind,fly_act,Actors.act,map_inv,map_inv,inv_inv,
    Pi.one_apply,Baton.received_eq _ 1 _ rfl 1 rfl]

variable (m : ℕ) [NeZero m]

def gust (v : S.loft l A) : Pilot R A :=
  fun i => (crew (v.2.shave m) i).close

set_option backward.isDefEq.respectTransparency.types false in
lemma shave_edge (v : S.loft l A) (i) :
    (crew v.2 i).edge = (crew (v.2.shave m) i).edge := by
  funext j
  apply Baton.edge_ext
  change (Actors.outgoing (crew v.2 i)).before j =
         (Actors.outgoing (crew (v.2.shave m) i)).before j
  rw [outgoing_crew,outgoing_crew]
  apply Gauge.matrix_injective
  change Gauge.matrix ((roll v.2).block (.inl ⟨i,j⟩)) =
    Gauge.matrix ((roll (v.2.shave m)).block (.inl ⟨i,j⟩))
  rw [matrix_block_roll,matrix_block_roll,add_right_inj]
  refine funext fun _ => Matrix.ext fun _ _ => WittVector.ext_digit fun d => ?_
  simp [delta,digit_raw,pad,shave]

lemma backwind_gust (x : S.FullMat A) (v : S.loft l A) :
    backwind (fun i => twistW R A (gust m v i)) x v =
      fly m (twistW R A) x v.2 := by
  funext i
  erw [backwind,gust,Baton.received_eq _ _ _ (shave_edge m v i) (twistW R A) rfl,
    outgoing_crew]
  rfl

omit [NeZero l] in
def windDigit (S : Shape R) (i : R.I) (e : R.E) (j k : Fin R.n) (d : Fin l) : S.Wing l :=
  ⟨(⟨.inr i,e,j,k⟩,d),fun h => h.1⟩

omit [NeZero m] in
lemma close_digit (v : S.loft l A) (i : R.I) (e j k d) :
    (Rema (crew v.2 i).close e j k).digit d =
      if hd : d < l then v.1 (S.windDigit i e j k ⟨d,hd⟩) else 0 := by
  rw [show (crew v.2 i).close = (roll v.2).block (.inr i) from rfl,
    rema_roll,digit_raw]
  split
  · erw [pad,dite_eq_right (fun h => h.1)]; rfl
  · rfl

lemma gust_digit (h : m ≤ l) (v : S.loft l A) (i : R.I) (e j k d) :
    (Rema (gust m v i) e j k).digit d =
      if hd : d < m then v.1 (S.windDigit i e j k ⟨d,hd.trans_le h⟩) else 0 := by
  let w : S.loft l A := ⟨_,v.2.shave m⟩
  rw [show gust m v i = (crew w.2 i).close from rfl,close_digit]
  split
  · rfl
  · rw [dite_eq_right (by omega)]

omit [NeZero m] in
lemma hasClose_iff (hl : m ≤ l) :
    HasClose m v h ↔ ∀ i e j k (d : Fin m),
      v.1 (S.windDigit i e j k (d.castLE hl)) = (Rema (h i) e j k).digit d := by
  refine forall_congr' fun i => ?_
  rw [← Gauge.matrix_injective.eq_iff, ← sub_left_inj (a:=1),
    ← rem_trunc, ← rem_trunc]
  constructor
  · intro a e j k d
    have b := (JetRing.of_eq_iff (Rema (crew v.2 i).close e j k)
      (Rema (h i) e j k)).mp (congrArg (fun z => z e j k) a) d (by simp)
    rw [← WittVector.digit_pow, ← WittVector.digit_pow,close_digit,
      dite_eq_left (d.isLt.trans_le hl)] at b
    exact (powMulEquiv (R.Coord A) (R.p ^ d.val)).injective b
  · intro a
    refine funext fun e => Matrix.ext fun j k =>
      (JetRing.of_eq_iff (Rema _ _ _ _) (Rema _ _ _ _)).mpr fun d hd => ?_
    have dm : d < m := by simpa using hd
    rw [← WittVector.digit_pow, ← WittVector.digit_pow,close_digit,
      dite_eq_left (dm.trans_le hl)]
    exact congrArg _ (a _ _ _ ⟨d,dm⟩)

lemma hasClose_gust (hl : m ≤ l) (v : S.loft l A) : HasClose m v (gust m v) := by
  rw [hasClose_iff m hl]
  intro i e j k d
  rw [gust_digit m hl,dite_eq_left d.isLt]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
