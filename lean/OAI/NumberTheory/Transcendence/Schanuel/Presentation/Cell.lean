module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Component
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ThermalScale
import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

open ShiftedLattice Filter Topology

section

variable {I A B : Type} {a m b n : ℝ}

/-- Finite-budget small presentation. -/
abbrev PP.Small (p : PP A) (a m : ℝ) : Prop := p.gen.Small a m

lemma Gen.Small.pp {g : Gen A} (h : g.Small a m) : g.pp.Small a m :=
  h.rows _ (by exact Equiv.injective _)

namespace PP.Small

variable {p : PP A} {q : PP B}

lemma mono (h : p.Small a m) (hb : a ≤ b) (hn : m ≤ n) : p.Small b n :=
  Gen.Small.mono h hb hn

lemma reindex (h : p.Small a m) (e : A ≃ B) : (p.reindex e).Small a m :=
  h.rows _ (by exact Equiv.injective _)

lemma push [Fintype A] (h : p.Small a m) (M : Matrix B A ℂ) (hs : Surj M) :
    (p.push M hs).Small a m :=
  Gen.Small.push h _ (Surj.one.blocks hs)

lemma fiber [Fintype A] {p : PP (A ⊕ B)} (h : p.Small a m) : p.fiber.Small a m :=
  h.rows _ (by exact Equiv.injective _)

lemma pull [Fintype A] [Fintype B] (h : q.Small a m) (M : Matrix B A ℂ) (hi : Inj M) :
    (q.pull M hi).Small a m :=
  (h.push _ _).fiber

lemma sigma [Fintype I] [Nonempty I] {T : I → Type} {qs : ∀ i, PP (T i)} {ms : I → ℝ}
    (h : ∀ i, (qs i).Small a (ms i)) {r : ℝ} (hr : ∀ i, (qs i).portLayout.rad ≤ r) :
    (PP.sigma qs).Small (a + 4 * r * Real.log (Fintype.card I)) (∑ i, ms i) :=
  (Gen.Small.sigma h r hr).rows _ (by exact Equiv.injective _)

lemma sum (h : p.Small a m) (k : q.Small b n) :
    (p.sum q).Small (max a b + 4 * max p.portLayout.rad q.portLayout.rad * Real.log 2) (m + n) := by
  have t : ∀ i : Bool, (sides p q i).Small (max a b) (bif i then n else m)
    | false => h.mono (le_max_left ..) le_rfl
    | true => k.mono (le_max_right ..) le_rfl
  have hr : ∀ i : Bool, (sides p q i).portLayout.rad ≤ max p.portLayout.rad q.portLayout.rad
    | false => le_max_left ..
    | true => le_max_right ..
  apply reindex
  simpa [add_comm] using sigma t hr

lemma prod [Fintype A] [Fintype B] (h : p.Small a m) (k : q.Small b n) :
    (p.prod q).Small (a + b) (m * n) :=
  (Gen.Small.prod h k).rows _ (by exact Equiv.injective _)

end PP.Small

end

variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y : Frame ι}

namespace Rep

variable {p : Rep W d X} {q : Rep W d Y}

/-- Small witness with mildly growing budgets. -/
def Small (p : Rep W d X) : Prop :=
  ∃ a m : ι → ℝ,
    W.Mild (fun i => a i / W.eps i) ∧
    W.Mild (fun i => m i / d i) ∧
    ∀ᶠ i in W.U, (p.pp i).Small (a i) (m i)

namespace Small

lemma witnesses (h : p.Small) :
    ∃ a m : ι → ℝ,
      W.Mild (fun i => a i / W.eps i) ∧
      W.Mild (fun i => m i / d i) ∧
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ m i) ∧
      ∀ᶠ i in W.U, (p.pp i).Small (a i) (m i) := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  refine ⟨fun i => max (a i) 0, fun i => max (m i) 0, ?_, ?_,
    fun _ => le_max_right .., fun _ => le_max_right ..,
    h.mono fun _ hi => hi.mono (le_max_left ..) (le_max_left ..)⟩
  · simpa [← max_div_div_right (W.eps_pos _).le] using ha.max (W.mild_const 0)
  · simpa [← max_div_div_right (d.pos _).le] using hm.max (W.mild_const 0)

lemma ofGen {g : ∀ i, Gen (X i)} {a m : ι → ℝ}
    (ha : W.Mild (fun i => a i / W.eps i)) (hm : W.Mild (fun i => m i / d i))
    (h : ∀ᶠ i in W.U, (g i).Small (a i) (m i)) {hs hr} :
    (Rep.ofGen (W := W) (d := d) X g hs hr).Small :=
  ⟨a,m,ha,hm,h.mono fun _ hi => hi.pp⟩

lemma rescale (h : p.Small) (s : W.Fits d e) : (p.rescale s).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm.rescale s,h⟩

lemma reindex (h : p.Small) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : (p.reindex Y s).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm,h.mono fun _ hi => hi.reindex _⟩

lemma push (h : p.Small) (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    (p.push Y M hs).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm,h.mono fun i hi => hi.push _ (hs i)⟩

lemma pull (h : q.Small) (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    (q.pull X M hs).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm,h.mono fun i hi => hi.pull _ (hs i)⟩

lemma shift (h : p.Small) (s : ℝ) : (p.shift s).Small := h.push _ _ _

lemma sum (h : p.Small) (k : q.Small) : (p.sum q).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  obtain ⟨b,n,hb,hn,k⟩ := k
  refine ⟨_,_,?_,?_,(h.and k).mono fun _ hi => hi.1.sum hi.2⟩
  · refine ((ha.max hb).add ((p.rad.max q.rad).const_mul
      (show 0 ≤ 4 * Real.log 2 by positivity))).of_le fun i => le_of_eq ?_
    simp only [max_div_div_right (W.eps_pos i).le]
    ring
  · simpa only [add_div] using hm.add hn

lemma merge (h : p.Small) (k : q.Small) (M : Mats Y X) : (p.merge q M).Small :=
  (h.sum k).push _ _ _

lemma guardAlong (h : p.Small) (k : q.Small) (M : Mats Y X) : (p.guardAlong q M).Small :=
  (h.sum k).pull _ _ _

lemma prod {q : Rep W e Y} (h : p.Small) (k : q.Small) : (p.prod q).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  obtain ⟨b,n,hb,hn,_,hn',k⟩ := k.witnesses
  refine ⟨_,_,?_,?_,(h.and k).mono fun _ hi => hi.1.prod hi.2⟩
  · simpa only [add_div] using ha.add hb
  · simpa [div_mul_div_comm] using hm.mul hn (fun i => div_nonneg (hn' i) (e.pos i).le)

end Small

lemma small_wire (W : Env ι) (R : Reg ι) (y : ι → ℝ) h :
    (wire W R y h).Small :=
  .ofGen (by simpa using W.mild_const 0) (wire W R y h).dim
    (.of_forall fun _ => .wire ..)

lemma small_origin (W : Env ι) (R : Reg ι) : (origin W R).Small := small_wire ..

end Rep

/-- Has a small representative. -/
def Lat.Small (x : Lat W d X) : Prop :=
  ∃ p : Rep W d X, p.Small ∧ p.lat = x

lemma Rep.Small.lat {p : Rep W d X} (h : p.Small) : p.lat.Small := ⟨_,h,rfl⟩

lemma small_origin (W : Env ι) (R : Reg ι) : (origin W R).Small := (Rep.small_origin ..).lat

variable [Sound]

namespace Lat.Small

variable {x x' : Lat W d X} {y : Lat W d Y}

lemma rescale (h : x.Small) (s : W.Fits d e) : (x.rescale s).Small := by
  obtain ⟨p,h,rfl⟩ := h
  exact ⟨_,h.rescale s,Rep.rescale_lat ..⟩

lemma push (h : x.Small) (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    (x.push Y M hs).Small := by
  obtain ⟨p,h,rfl⟩ := h
  exact ⟨_,h.push _ _ hs,Rep.push_lat ..⟩

lemma pull (h : y.Small) (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    (y.pull X M hs).Small := by
  obtain ⟨p,h,rfl⟩ := h
  exact ⟨_,h.pull _ _ hs,Rep.pull_lat ..⟩

lemma shift (h : x.Small) (s : ℝ) : (shift x s).Small := h.push ..

lemma sum (h : x.Small) (k : y.Small) : (x.sum y).Small := by
  obtain ⟨p,h,rfl⟩ := h
  obtain ⟨q,k,rfl⟩ := k
  exact ⟨_,h.sum k,Rep.sum_lat ..⟩

lemma merge (h : x.Small) (k : y.Small) (M : Mats Y X) : (x.merge y M).Small :=
  (h.sum k).push ..

lemma guardAlong (h : x.Small) (k : y.Small) (M : Mats Y X) : (x.guardAlong y M).Small :=
  (h.sum k).pull ..

lemma sup (h : x.Small) (k : x'.Small) : (x ⊔ x').Small := h.merge k 1

lemma inf (h : x.Small) (k : x'.Small) : (x ⊓ x').Small := h.guardAlong k 1

end Lat.Small

lemma Lat.vol_legal (x : Lat W d X) : vol x ∈ HeightGroup.legal := trim_legal ..

instance (W : Env ι) (R : Reg ι) : IsOrigin (origin W R) where
  vol_mem := Lat.vol_legal
  vol_origin := vol_origin ..
  vol_shift_origin s := by rw [Floor.vol_shift, vol_origin, zero_add, liftH_ht]

/-- Origin component. -/
abbrev Space (W : Env ι) (R : Reg ι) := Component (origin W R)

/-- Small part of the origin component. -/
structure Cell (W : Env ι) (R : ThermalReg W.thermalScale) where
  point : Space W R
  small : point.val.Small

def spaceO (W : Env ι) (R : Reg ι) : Space W R := .origin _

@[simp] lemma val_spaceO (W : Env ι) (R : Reg ι) : (spaceO W R).val = origin W R := rfl

@[simp] lemma vol_spaceO (W : Env ι) (R : Reg ι) : vol (spaceO W R) = 0 :=
  Component.vol_origin

def cellO (W : Env ι) (R : ThermalReg W.thermalScale) : Cell W R := ⟨spaceO W R, small_origin ..⟩

namespace Cell

variable {R : ThermalReg W.thermalScale}
instance : Inhabited (Cell W R) := ⟨cellO W R⟩

/-- As lattice. -/
abbrev val (x : Cell W R) : Floor W R := x.point.val

lemma same (x : Cell W R) : Same (origin W R) x.val := x.point.same

lemma point_injective : Function.Injective (point (W := W) (R := R)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl
  rfl

lemma val_injective : Function.Injective (val (W := W) (R := R)) :=
  Component.val_injective.comp point_injective

@[ext] lemma ext {x y : Cell W R} (h : x.val = y.val) : x = y := val_injective h

instance : Lattice (Cell W R) := by
  letI : LE (Cell W R) := ⟨fun x y => x.point ≤ y.point⟩
  letI : LT (Cell W R) := ⟨fun x y => x.point < y.point⟩
  letI : Max (Cell W R) :=
    ⟨fun x y => ⟨x.point ⊔ y.point, x.small.sup y.small⟩⟩
  letI : Min (Cell W R) :=
    ⟨fun x y => ⟨x.point ⊓ y.point, x.small.inf y.small⟩⟩
  exact point_injective.lattice point Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : Book (Cell W R) where
  vol x := vol x.point
  vol_strictMono _ _ h := vol_strictMono h
  vol_sup_add_vol_inf x y := vol_sup_add_vol_inf x.point y.point
  shift x s := ⟨shift x.point s, x.small.shift s⟩
  shift_zero _ := point_injective (shift_zero _)
  shift_shift _ _ _ := point_injective (shift_shift ..)
  shift_mono_left s x y h := shift_mono_left s (show x.point ≤ y.point from h)
  shift_mono_right x _ _ h := shift_mono_right x.point h
  vol_shift_sub x y s := vol_shift_sub x.point y.point s
  vol_shift x s := vol_shift x.point s

instance : MetricSpace (Cell W R) := MetricSpace.induced point point_injective inferInstance

instance : Priced (Cell W R) where
  integrable_call x y := integrable_call x.point y.point
  dist_sq x y := Priced.dist_sq x.point y.point

instance : TopologicalLattice (Cell W R) := topologicalLattice

lemma isometry_point : Isometry (point (W := W) (R := R)) := fun _ _ => rfl

@[fun_prop] lemma continuous_point : Continuous (point (W := W) (R := R)) :=
  isometry_point.continuous

variable (x y : Cell W R) (s : ℝ)

lemma dist_point : dist x.point y.point = dist x y := rfl

lemma vol_point : vol x.point = vol x := rfl
lemma gap_point : gap x.point y.point = gap x y := rfl
lemma call_point : call x.point y.point s = call x y s := rfl
lemma tail_point : tail x.point y.point s = tail x y s := rfl

lemma liftH_vol : liftH (vol x) = vol x.val := x.point.liftH_vol
lemma liftH_gap : liftH (gap x y) = gap x.val y.val := x.point.liftH_gap y.point
lemma liftH_call : liftH (call x y s) = call x.val y.val s := x.point.liftH_call y.point s

@[simp] lemma point_sup : (x ⊔ y).point = x.point ⊔ y.point := rfl
@[simp] lemma point_inf : (x ⊓ y).point = x.point ⊓ y.point := rfl
@[simp] lemma point_shift : (shift x s).point = shift x.point s := rfl
lemma point_le : x.point ≤ y.point ↔ x ≤ y := Iff.rfl

@[simp] lemma val_sup : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_inf : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_shift : (shift x s).val = shift x.val s := rfl
lemma val_le : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp] lemma val_mk (x : Space W R) h : (Cell.mk (R := R) x h).val = x.val := rfl

end Cell

@[simp] lemma point_cellO (W : Env ι) (R : ThermalReg W.thermalScale) :
    (cellO W R).point = spaceO W R := rfl

@[simp] lemma val_cellO (W : Env ι) (R : ThermalReg W.thermalScale) :
    (cellO W R).val = origin W R := rfl

@[simp] lemma vol_cellO (W : Env ι) (R : ThermalReg W.thermalScale) :
    vol (cellO W R) = 0 := vol_spaceO W R

variable {R₀ : Reg ι}
instance : TopologicalLattice (Space W R₀) := topologicalLattice

/-! ### Slow diagonal extraction -/

section
omit [Sound]

namespace Pace

/-- Property holds for sufficiently slowly growing diagonals.
The definition records a sufficient countable list of largeness conditions. -/
def Slow (P : Pace ι) (D : (ι → ℕ) → Prop) : Prop :=
  ∃ H : ℕ → ι → Prop, (∀ n, ∀ᶠ i in P.U, H n i) ∧ ∀ j : ι → ℕ, Tendsto j P.U atTop →
    (∀ᶠ i in P.U, H (j i) i) → D j

variable {P : Pace ι} {D E : (ι → ℕ) → Prop}

lemma Slow.mono (h : P.Slow D) (f : ∀ j, D j → E j) : P.Slow E := by
  obtain ⟨H,h,k⟩ := h
  exact ⟨H,h,fun j hj hd => f j (k j hj hd)⟩

lemma Slow.and (h : P.Slow D) (k : P.Slow E) : P.Slow (fun j => D j ∧ E j) := by
  obtain ⟨H,h,f⟩ := h
  obtain ⟨G,k,g⟩ := k
  exact ⟨fun n i => H n i ∧ G n i, fun n => (h n).and (k n),
    fun j hj hd => ⟨f j hj (eventually_and.mp hd).1,g j hj (eventually_and.mp hd).2⟩⟩

lemma slow_eventually {H : ℕ → ι → Prop} (h : ∀ n, ∀ᶠ i in P.U, H n i) :
    P.Slow (fun j => ∀ᶠ i in P.U, H (j i) i) :=
  ⟨_, h, fun _ _ hd => hd⟩

lemma slow_all_nat {D : ℕ → (ι → ℕ) → Prop} (h : ∀ n, P.Slow (D n)) :
    P.Slow (fun j => ∀ n, D n j) := by
  choose H h k using h
  refine ⟨fun m i => ∀ n ∈ Finset.Iic m, H n m i,
    fun m => (Finset.eventually_all _).mpr fun n _ => h n m,
    fun j hj hd n => k n j hj ?_⟩
  filter_upwards [hd, hj.eventually (eventually_ge_atTop n)] with i hi hn using
    hi _ (Finset.mem_Iic.mpr hn)

lemma slow_eventually_tail {H : ℕ → ι → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ i in P.U, H n i) :
    P.Slow (fun j => ∀ᶠ i in P.U, H (j i) i) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  refine ⟨fun m i => H (max m n) i, fun m => hn _ (le_max_right ..), fun j hj hd => ?_⟩
  filter_upwards [hd, hj.eventually (eventually_ge_atTop n)] with i hi hn
  rwa [max_eq_left hn] at hi

lemma slow_mild {f : ℕ → ι → ℝ} (h : ∀ n, P.Mild (f n)) :
    P.Slow (fun j => P.Mild (fun i => f (j i) i)) := by
  simp only [mild_iff_countable] at h ⊢
  exact slow_all_nat fun n => slow_eventually fun m => h m n

private lemma trim_le_countable {u : Ultrafilter ι} {f g : ι → ℝ} :
    trim u f ≤ trim u g ↔ ∀ n : ℕ, ∀ᶠ i in u, f i < g i + 1 / ((n : ℝ) + 1) := by
  rw [trim_le_iff]
  refine ⟨fun h n => h _ (by positivity), fun h c hc => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc
  exact (h n).mono fun _ hi => hi.trans (by gcongr)

lemma slow_trim_le {f g : ℕ → ι → ℝ}
    (h : ∀ᶠ n in atTop, trim P.U (f n) ≤ trim P.U (g n)) :
    P.Slow (fun j => trim P.U (fun i => f (j i) i) ≤ trim P.U (fun i => g (j i) i)) := by
  simp only [trim_le_countable] at h ⊢
  exact slow_all_nat fun n => slow_eventually_tail (h.mono fun _ hm => hm n)

lemma slow_liftH {f : ℕ → ι → ℝ} {r : ℝ} (h : ∀ᶠ n in atTop, trim P.U (f n) ≤ liftH r) :
    P.Slow (fun j => trim P.U (fun i => f (j i) i) ≤ liftH r) := by
  simp only [liftH_ht, ← trim_const] at h ⊢
  exact slow_trim_le h

lemma Slow.exists (h : P.Slow D) : ∃ j, Tendsto j P.U atTop ∧ D j := by
  have he : Tendsto P.eps P.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.eps_zero,.of_forall fun i => P.eps_pos i⟩
  have : CAT.UL.Free P.U :=
    ⟨_, tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp he)⟩
  obtain ⟨H,h,k⟩ := h
  obtain ⟨j,hj,hd⟩ := CAT.UL.diagonal h
  exact ⟨j,hj,k j hj hd⟩

end Pace

open Pace

lemma Rep.slow (p : ℕ → Rep W d X) :
    W.Slow (fun j => ∃ q : Rep W d X, ∀ i, q.pp i = (p (j i)).pp i) :=
  ((slow_mild (fun n => (p n).size)).and (slow_mild (fun n => (p n).rad))).mono
    fun _ h => ⟨⟨_,h.1,h.2⟩,fun _ => rfl⟩

lemma Rep.slow_small {p : ℕ → Rep W d X} (h : ∀ n, (p n).Small) :
    W.Slow (fun j => ∃ q : Rep W d X, (∀ i, q.pp i = (p (j i)).pp i) ∧ q.Small) := by
  choose a m ha hm h using h
  apply ((slow p).and ((slow_mild ha).and ((slow_mild hm).and (slow_eventually h)))).mono
  rintro j ⟨⟨q,rfl'⟩,ha,hm,h⟩
  refine ⟨q,rfl', fun i => a (j i) i, fun i => m (j i) i, ha, hm,
    h.mono (fun i hi => ?_)⟩
  rwa [rfl']

end

/-! ### Closure and completeness -/

/-- Finite precursor of a gap (total, not normalized). -/
def PP.jointGain {A : Type} [Fintype A] [DecidableEq A] (p q : PP A) (b : VolumeData) : ℝ :=
  (p.merge q 1).total b - q.total b

lemma Rep.gap_lat (p q : Rep W d X) :
    gap p.lat q.lat = trim W.U (fun i => (p.pp i).jointGain (q.pp i) (W.bell i) / d i) := by
  rw [gap, ← Lat.merge_one, ← merge_lat, vol_lat, vol_lat, vol, vol, ← trim_sub]
  simp [PP.jointGain, sub_div]

lemma Rep.closeable (F : Rep W d X → Prop)
    (hs : ∀ p : ℕ → Rep W d X, (∀ n, F (p n)) →
      W.Slow (fun j => ∃ q : Rep W d X, (∀ i, q.pp i = (p (j i)).pp i) ∧ F q)) :
    Closeable (fun x => ∃ p, F p ∧ p.lat = x) := by
  intro x r h
  choose z hz using fun n => (x n).exists_rep
  have h' (n : ℕ) : ∃ p, F p ∧ ∀ m ≤ n,
      gap (z m).lat p.lat ≤ liftH (r m) ∧ gap p.lat (z m).lat ≤ liftH (r m) := by
    obtain ⟨_,⟨p,hp,rfl⟩,hy⟩ := h n
    exact ⟨p,hp,by simpa only [hz]⟩
  choose p hp hg using h'
  simp only [gap_lat] at hg
  have hd := Pace.slow_all_nat (P := W.toPace) fun m =>
    (Pace.slow_liftH ((eventually_ge_atTop m).mono fun n hn => (hg n m hn).1)).and
    (Pace.slow_liftH ((eventually_ge_atTop m).mono fun n hn => (hg n m hn).2))
  obtain ⟨j,_,⟨q,hq,hF⟩,hd⟩ := ((hs p hp).and hd).exists
  refine ⟨q.lat,⟨q,hF,rfl⟩,fun m => ?_⟩
  simpa only [← hz, gap_lat, hq] using hd m

lemma Lat.closeable_small : Closeable (Lat.Small (W := W) (d := d) (X := X)) :=
  Rep.closeable _ fun _ h => Rep.slow_small h

lemma Lat.closeable : Closeable (fun _ : Lat W d X => True) := by
  have e : (fun x : Lat W d X => ∃ p : Rep W d X, True ∧ p.lat = x) = (fun _ => True) := by
    ext x
    simp [exists_rep]
  rw [← e]
  exact Rep.closeable _ fun p _ => by simpa only [and_true] using Rep.slow p

instance : CompleteSpace (Space W R₀) := Component.completeSpace Lat.closeable

lemma isClosed_small : IsClosed {x : Space W R₀ | x.val.Small} :=
  (Component.complete_on Lat.closeable_small).isClosed

variable {R : ThermalReg W.thermalScale}
instance : CompleteSpace (Cell W R) := by
  apply Cell.isometry_point.isUniformInducing.completeSpace
  have e : Set.range (Cell.point (W := W) (R := R)) = {x | x.val.Small} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.small
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
  rw [e]
  exact Component.complete_on Lat.closeable_small

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
