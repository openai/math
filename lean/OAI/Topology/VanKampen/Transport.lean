import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.PartitionOfUnity

/-!
Path transport respects concatenation and homotopy. On a path-connected space, its restriction to
based loops determines it up to gauge.
-/

/-! ## Path order conventions -/

namespace OAI.Topology.VanKampen

noncomputable section
open MulOpposite (op unop)
open scoped unitInterval
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x y z w : X} {u : Y}
variable {G : Type*} [Group G]

abbrev Loops (X : Type*) [TopologicalSpace X] (x : X) := (FundamentalGroup X x)ᵐᵒᵖ

abbrev Arrow (x y : X) := Path.Homotopic.Quotient x y

abbrev toLoop (p : Arrow x x) : Loops X x := op p

abbrev ofLoop (p : Loops X x) : Arrow x x := unop p

scoped infixr:64 " ▷ " => Path.Homotopic.Quotient.trans

@[simp] theorem symm_trans_cancel (p : Arrow x y) (q : Arrow y z) : p.symm ▷ p ▷ q = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc]; simp

@[simp] theorem symm_refl (x : X) : (Path.Homotopic.Quotient.refl x).symm = .refl x := by
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm]; simp

@[simp] lemma map_refl (f : C(X, Y)) (x : X) :
    (Path.Homotopic.Quotient.refl x).map f = .refl (f x) := rfl

@[simp] lemma map_trans (f : C(X, Y)) (p : Arrow x y) (q : Arrow y z) :
    (p ▷ q).map f = p.map f ▷ q.map f := by
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans, Path.map_trans]

@[simp] lemma ofLoop_toLoop (p : Arrow x x) : ofLoop (toLoop p) = p := rfl

@[simp] lemma toLoop_refl : toLoop (.refl x) = 1 := rfl

lemma toLoop_trans (p q : Arrow x x) : toLoop (p ▷ q) = toLoop p * toLoop q := rfl

/-- Map loops along a continuous map with choice of base change. -/
def inducedHom (f : C(X, Y)) (a : Arrow u (f x)) : Loops X x →* Loops Y u where
  toFun p := toLoop (a ▷ (ofLoop p).map f ▷ a.symm)
  map_one' := by
    change toLoop (a ▷ (Path.Homotopic.Quotient.refl x).map f ▷ a.symm) = 1
    simp
  map_mul' p q := by
    change toLoop (a ▷ (ofLoop p ▷ ofLoop q).map f ▷ a.symm) =
      toLoop ((a ▷ (ofLoop p).map f ▷ a.symm) ▷ a ▷ (ofLoop q).map f ▷ a.symm)
    simp

/-- Functor from path classes to the one-object groupoid on `G` (same traversal convention). -/
structure Transport (X : Type*) (G : Type*) [TopologicalSpace X] [Group G] where
  val : {x y : X} → Arrow x y → G
  val_id (x : X) : val (.refl x) = 1
  val_trans {x y z : X} (p : Arrow x y) (q : Arrow y z) : val (p ▷ q) = val p * val q

namespace Transport
attribute [simp] val_id val_trans
variable (T S : Transport X G)

@[ext]
theorem ext (h : ∀ x y (p : Arrow x y), T.val p = S.val p) : T = S := by
  cases T; cases S; congr; funext; exact h _ _ _

@[simp] theorem val_symm (p : Arrow x y) : T.val p.symm = (T.val p)⁻¹ := by
  apply mul_left_cancel (a := T.val p)
  simp [← val_trans]

/-- Value on a specific path representative. -/
def path (p : Path x y) : G := T.val (Path.Homotopic.Quotient.mk p)

@[simp] theorem path_refl (x : X) : T.path (Path.refl x) = 1 := by simp [path]

@[simp] theorem path_trans (p : Path x y) (q : Path y z) : T.path (p.trans q) =
    T.path p * T.path q := by simp [path]

theorem path_homotopic {p q : Path x y} (h : p.Homotopic q) : T.path p = T.path q :=
  congrArg (fun (p : Arrow x y) => T.val p) (Path.Homotopic.Quotient.eq.mpr h)

theorem path_congr {p : Path x y} {q : Path z w} (h : ∀ t, p t = q t) : T.path p = T.path q := by
  obtain rfl : x = z := by simpa using h 0
  obtain rfl : y = w := by simpa using h 1
  congr
  ext; apply h

theorem ext_path (h : ∀ x y (p : Path x y), T.path p = S.path p) : T = S := by
  apply ext; intro _ _ p; induction p using Path.Homotopic.Quotient.ind; apply h

def pull (f : C(Y, X)) : Transport Y G where
  val p := T.val (p.map f)
  val_id _ := by simp
  val_trans _ _ := by simp

@[simp] lemma val_pull (f : C(Y, X)) {u v : Y} (p : Arrow u v) :
    (T.pull f).val p = T.val (p.map f) := rfl

lemma pull_comp (f : C(Y, X)) (g : C(Z, Y)) : T.pull (f.comp g) = (T.pull f).pull g := by
  apply ext; intros; rw [val_pull, Path.Homotopic.Quotient.map_comp]; rfl

lemma path_pull (f : C(Y, X)) {u v : Y} (p : Path u v) : (T.pull f).path p =
    T.path (p.map f.continuous) := rfl

/-- Specialize to a basepoint. -/
def loops (x : X) : Loops X x →* G where
  toFun p := T.val (ofLoop p)
  map_mul' p q := T.val_trans (ofLoop p) (ofLoop q)
  map_one' := T.val_id x

@[simp] lemma loops_apply (p : Loops X x) : T.loops x p = T.val (ofLoop p) := rfl

/-- Given a path function respecting homotopy, constants and concatenation, pass to transport. -/
def ofPath (v : ∀ {x y : X}, Path x y → G)
    (h0 : ∀ (x : X), v (Path.refl x) = 1)
    (hc : ∀ {x y z : X} (p : Path x y) (q : Path y z), v (p.trans q) = v p * v q)
    (ht : ∀ {x y : X} (p q : Path x y), p.Homotopic q → v p = v q) : Transport X G where
  val := fun {x y} => Quotient.lift v (@ht x y)
  val_id := h0
  val_trans p q := by induction p using Path.Homotopic.Quotient.ind; induction q using Path.Homotopic.Quotient.ind; apply hc

/-- Change coordinates independently at each point. -/
def gauge (k : X → G) : Transport X G where
  val {x y} p := k x * T.val p * (k y)⁻¹
  val_id _ := by simp
  val_trans _ _ := by simp; group

@[simp] lemma gauge_val (k : X → G) (p : Arrow x y) :
    (T.gauge k).val p = k x * T.val p * (k y)⁻¹ := rfl

lemma pull_gauge (k : X → G) (f : C(Y, X)) : (T.gauge k).pull f = (T.pull f).gauge (k ∘ f) := rfl

variable [PathConnectedSpace X]

/-- Choose path classes to every point, normalized at basepoint. -/
def chosenPath (x y : X) : Arrow x y := by
  classical exact if h : y = x then (Path.Homotopic.Quotient.refl x).cast rfl h
    else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)

@[simp] lemma chosenPath_self (x : X) : chosenPath x x = .refl x := by simp [chosenPath]

def ofLoops (u : Loops X x →* G) : Transport X G where
  val {y z} p := u (toLoop (chosenPath x y ▷ p ▷ (chosenPath x z).symm))
  val_id _ := by simp
  val_trans p q := by rw [← map_mul u, ← toLoop_trans]; simp

@[simp] lemma loops_ofLoops (u : Loops X x →* G) : (ofLoops u).loops x = u := by
  ext p; simp [ofLoops]

/-- Agreement on based loops up to conjugation gives a change of gauge. -/
lemma exists_gauge (x : X) (b : G)
    (h : ∀ p : Arrow x x, S.val p = b * T.val p * b⁻¹) :
    ∃ k : X → G, S = T.gauge k ∧ k x = b := by
  let k (y : X) := (S.val (chosenPath x y))⁻¹ * b * T.val (chosenPath x y)
  refine ⟨k, ?_, by simp [k]⟩
  apply ext
  intro y z p
  have hv := h (chosenPath x y ▷ p ▷ (chosenPath x z).symm)
  simp only [val_trans, val_symm] at hv
  simp only [gauge_val, k]
  calc
    S.val p = (S.val (chosenPath x y))⁻¹ * (S.val (chosenPath x y) * (S.val p * (S.val (chosenPath x z))⁻¹)) *
        S.val (chosenPath x z) := by group
    _ = _ := by rw [hv]; group

lemma gauge_unique (x : X) {k k' : X → G} (e : k x = k' x) (h : T.gauge k = T.gauge k') :
    k = k' := by
  funext y
  have hv := congrArg (fun (S : Transport X G) => S.val (chosenPath y x)) h
  simp only [gauge_val, e] at hv
  exact mul_right_cancel (mul_right_cancel hv)

end Transport
end

end OAI.Topology.VanKampen

/-! ## Transport along a subdivided path -/

namespace OAI.Topology.VanKampen

noncomputable section

open Set
open scoped unitInterval
variable {X Y G : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type*} {x y : X}

scoped instance contractible_interval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace (by exact ⟨0, left_mem_Icc.mpr zero_le_one⟩)

def inclusion (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

def restrictPath (p : Path x y) (U : Set X) (h : ∀ t, p t ∈ U) : Path
    (⟨x, by simpa using h 0⟩ : U) ⟨y, by simpa using h 1⟩ where
  toFun t := ⟨p t, h t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

/-- The overlap condition can be expressed without inclusions or endpoint casts. -/
def AgreeOnOverlaps {U : ι → Set X} (T : ∀ i, Transport (U i) G) : Prop :=
  ∀ i j, ∀ {a b : U i} {c d : U j} (p : Path a b) (q : Path c d),
    (∀ t, (p t).val = (q t).val) → (T i).path p = (T j).path q

/-- Straight segment, degenerate and descending cases allowed. -/
def segment (a b : I) : Path a b where
  toFun := Set.Icc.convexComb a b
  continuous_toFun := Set.Icc.continuous_convexComb a b
  source' := by simp
  target' := by simp

@[simp] lemma segment_apply (a b t : I) : segment a b t = Set.Icc.convexComb a b t := rfl

lemma segment_mem_Icc {a b : I} (h : a ≤ b) (t) : segment a b t ∈ Icc a b :=
  ⟨Icc.le_convexComb h t, Icc.convexComb_le h t⟩

def clip (a b : I) : C(I, I) := ⟨fun t => max a (min b t), by fun_prop⟩

lemma clip_mem {a b : I} (h : a ≤ b) (t) : clip a b t ∈ Icc a b :=
  ⟨le_max_left .., max_le h (min_le_left ..)⟩

lemma clip_eq {a b t : I} (h : t ∈ Icc a b) : clip a b t = t := by
  change max a (min b t) = t; rw [min_eq_right h.2, max_eq_right h.1]

variable {a b c d r s : I}
namespace Transport
variable {U : Set X} (T : Transport U G) (p : C(I, X))

/-- Transport along a subpath contained in an open set. -/
def subpath (h : a ≤ b) (m : MapsTo p (Icc a b) U) :=
  T.path (restrictPath ((segment a b).map p.continuous) U (fun t => m (segment_mem_Icc h t)))

lemma subpath_agree {A : ι → Set X} {T : ∀ i, Transport (A i) G} (w : AgreeOnOverlaps T) (i j)
    (h : a ≤ b) (m n) : (T i).subpath p h m = (T j).subpath p h n := w i j _ _ (fun _ => rfl)

lemma subpath_eq_of_map {u v : Y} (h : a ≤ b) (m : MapsTo p (Icc a b) U) (f : C(Y, U))
    (q : Path u v)
    (e : ∀ t, p (segment a b t) = (f (q t)).val) : T.subpath p h m = (T.pull f).path q :=
  T.path_congr (p := restrictPath ((segment a b).map p.continuous) U _)
    (q := q.map f.continuous) (fun t => Subtype.ext (e t))

/-- Restriction with domain still the whole interval. -/
def clipped (h : a ≤ b) (m : MapsTo p (Icc a b) U) : C(I, U) where
  toFun t := ⟨p (clip a b t), m (clip_mem h t)⟩
  continuous_toFun := (p.continuous.comp (clip a b).continuous).subtype_mk _

lemma subpath_clipped (h : a ≤ b) (k : r ≤ s) (m : MapsTo p (Icc a b) U) (ha : a ≤ r)
    (hb : s ≤ b) (u : MapsTo p (Icc r s) U) : T.subpath p k u =
    (T.pull (clipped p h m)).path (segment r s) := by
  apply T.subpath_eq_of_map p ; intro t
  change p _ = p (clip _ _ _)
  rw [clip_eq (Icc_subset_Icc ha hb (segment_mem_Icc k t))]

/-- Invariance under a constant parameter path. -/
lemma subpath_const (h : a ≤ b) (m : MapsTo p (Icc a b) U) (x : X)
    (e : ∀ t ∈ Icc a b, p t = x) : T.subpath p h m = 1 := by
  have hx := m (left_mem_Icc.mpr h)
  change p a ∈ U at hx; rw [e a (left_mem_Icc.mpr h)] at hx
  let q : U := ⟨x, hx⟩
  rw [← path_refl T q]
  apply T.path_congr
  intro t
  exact Subtype.ext (e _ (segment_mem_Icc h t))

lemma subpath_self (m : MapsTo p (Icc a a) U) : T.subpath p le_rfl m = 1 := by
  apply T.subpath_const p _ m (p a)
  simp

lemma subpath_join (hab : a ≤ b) (hbc : b ≤ c) (m₁ : MapsTo p (Icc a b) U)
    (m₂ : MapsTo p (Icc b c) U) (m : MapsTo p (Icc a c) U) :
    T.subpath p hab m₁ * T.subpath p hbc m₂ = T.subpath p (hab.trans hbc) m := by
  rw [T.subpath_clipped p (hab.trans hbc) hab m le_rfl hbc,
      T.subpath_clipped p (hab.trans hbc) hbc m hab le_rfl,
      T.subpath_clipped p (hab.trans hbc) (hab.trans hbc) m le_rfl le_rfl]
  rw [← path_trans]; apply path_homotopic; apply SimplyConnectedSpace.paths_homotopic

/-- Global transports restricted to U agree with the local value. -/
lemma subpath_pull (S : Transport X G) (U : Set X) (h : a ≤ b) (m) :
    (S.pull (inclusion U)).subpath p h m = (S.pull p).path (segment a b) := by
  unfold subpath
  rw [path_pull, path_pull]
  apply S.path_congr; intro t; rfl

end Transport

variable {U : ι → Set X} (T : ∀ i, Transport (U i) G)
    (p : C(I, X))

def Parallel (k : I → G) (d : I) : Prop :=
  ∀ i {a b : I} (hab : a ≤ b) (_ : b ≤ d) (m : MapsTo p (Icc a b) (U i)),
    k a * (T i).subpath p hab m = k b

namespace Parallel
variable {p T}

/-- Extend a parallel function one interval. -/
lemma step (w : AgreeOnOverlaps T) {k : I → G} (h : Parallel T p k a) (e : a ≤ b) (i : ι)
    (m : MapsTo p (Icc a b) (U i)) :
    ∃ l : I → G, (∀ t, t ≤ a → l t = k t) ∧ Parallel T p l b := by
  classical
  let N (t : I) (hx : t ∈ Icc a b) :=
    k a * (T i).subpath p hx.1 (m.mono_left (Icc_subset_Icc_right hx.2))
  let l (t : I) := if h : t ∈ Icc a b then N t h else k t
  have old {t : I} (ha : t ≤ a) : l t = k t := by
    unfold l; split_ifs with hh
    · obtain rfl := le_antisymm ha hh.1; simp [N, Transport.subpath_self]
    · rfl
  have new (t : I) (ha : a ≤ t) (hb : t ≤ b) : l t = N t ⟨ha, hb⟩ :=
    dite_eq_left (show t ∈ Icc a b from ⟨ha, hb⟩)
  have on_new (r s : I) (har : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) (j : ι)
      (hn : MapsTo p (Icc r s) (U j)) : l r * (T j).subpath p hrs hn = l s := by
    have hm := m.mono_left (Icc_subset_Icc har hs)
    rw [Transport.subpath_agree p w j i hrs hn hm, new r har (hrs.trans hs),
        new s (har.trans hrs) hs]
    dsimp only [N]
    rw [mul_assoc, Transport.subpath_join (m := m.mono_left (Icc_subset_Icc_right hs))]
  refine ⟨l, fun _ => old, ?_⟩
  intro j r s hrs hs hj
  rcases le_total s a with hx|hx
  · rw [old (hrs.trans hx), old hx]; apply h j
    exact hx
  rcases le_total a r with hy|hy
  · exact on_new r s hy hrs hs j hj
  · have h₁ := hj.mono_left (Icc_subset_Icc_right hx)
    have h₂ := hj.mono_left (Icc_subset_Icc_left hy)
    have hh : l r * (T j).subpath p hy h₁ = l a := by rw [old hy, old le_rfl, h j hy le_rfl]
    rw [← (T j).subpath_join p hy hx h₁ h₂ _, ← mul_assoc, hh, on_new a s le_rfl hx hs]

variable (ou : ∀ i, IsOpen (U i)) (cu : ∀ x, ∃ i, x ∈ U i)
include ou cu

lemma partition (p : C(I, X)) : ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
    ∀ n, ∃ i, MapsTo p (Icc (t n) (t (n+1))) (U i) := by
  obtain ⟨t, t0, tm, ⟨n, hn⟩, m⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (ou i).preimage p.continuous) (fun x _ => mem_iUnion.mpr (cu (p x)))
  exact ⟨t, t0, tm, ⟨n, hn n le_rfl⟩, m⟩

theorem extend (w : AgreeOnOverlaps T) (p : C(I, X)) : ∃ k : I → G, k 0 = 1 ∧ Parallel T p k 1 := by
  obtain ⟨t, e, m, ⟨n, hn⟩, q⟩ := partition ou cu p
  suffices ∀ j, ∃ k : I → G, k 0 = 1 ∧ Parallel T p k (t j) by
    simpa only [hn] using this n
  intro j; induction j with
  | zero =>
    rw [e]; refine ⟨fun _ => 1, rfl, ?_⟩
    intro _ a b hab hb hq
    obtain rfl : a = b := le_antisymm hab (hb.trans bot_le)
    rw [Transport.subpath_self, mul_one]
  | succ j h =>
    obtain ⟨k, k0, h⟩ := h
    obtain ⟨i, hm⟩ := q j
    obtain ⟨l, hl, he⟩ := step w h (m (Nat.le_succ j)) i hm
    exact ⟨l, (hl 0 bot_le).trans k0, he⟩

lemma eq_on_interval {k l : I → G} (h : Parallel T p k d) (g : Parallel T p l d) (a : I)
    (ha : a ≤ d) (e : k 0 = l 0) : k a = l a := by
  obtain ⟨t, t0, m, ⟨n, hn⟩, q⟩ := partition ou cu p
  suffices ∀ j, k (min a (t j)) = l (min a (t j)) by
    rw [← min_eq_left (show a ≤ 1 from le_top), ← hn]
    exact this n
  intro j; induction j with
  | zero => simpa only [t0, min_eq_right (show (0 : I) ≤ a from bot_le)] using e
  | succ j eq =>
    obtain ⟨i, hi⟩ := q j
    rcases le_total a (t j) with hle|hle
    · rwa [min_eq_left (hle.trans (m (Nat.le_succ j))), ← min_eq_left hle]
    rw [min_eq_right hle] at eq
    have hrs := le_min hle (m (Nat.le_succ j))
    have hb := (min_le_left a (t (j+1))).trans ha
    have hj := hi.mono_left (Icc_subset_Icc_right (min_le_right a _))
    rw [← h i hrs hb hj, ← g i hrs hb hj, eq]

end Parallel
end

end OAI.Topology.VanKampen

/-! ## Basepoint changes -/

namespace OAI.Topology.VanKampen

noncomputable section

open _root_.Topology TopologicalSpace
variable {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
  [TopologicalSpace V]
variable {x x' : X} {y y' : Y} {u u' : U} {v v' : V}

abbrev asContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) :
    C(X, Y) :=
  ⟨f, f.continuous⟩

end

end OAI.Topology.VanKampen

/-! ## Paths in products -/

namespace OAI.Topology.VanKampen

open scoped unitInterval Function
open _root_.Topology Set
noncomputable section

variable {X Y E F Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace Z]
variable {u v w : X} {x y z : Y} {s t r : Z}

def sliceRight (f : C(X×Y, Z)) (y : Y) : C(X, Z) := ⟨fun x => f (x, y), by fun_prop⟩

end

end OAI.Topology.VanKampen

/-! ## Deforming maps with compact domain -/

namespace OAI.Topology.VanKampen

open scoped unitInterval
open Set _root_.Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : Set X}

structure DeformsCompactMaps (A : Set X) : Prop where
  exists_deformation : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y, X)),
    ∃ g : C(I×Y, X), (∀ y, g (0, y) = f y) ∧ (∀ y, g (1, y) ∈ A) ∧ ∀ y, f y ∈ A → ∀ t : I, g (t, y) = f y

namespace DeformsCompactMaps
variable (h : DeformsCompactMaps A)
include h

omit h in
lemma of_deformation_retract (g : C(I×X, X)) (a : ∀ x, g (0, x) = x) (b : ∀ x, g (1, x) ∈ A)
    (k : ∀ x ∈ A, ∀ t, g (t, x) = x) : DeformsCompactMaps A where
  exists_deformation f := ⟨g.comp (ContinuousMap.prodMap (ContinuousMap.id I) f), fun _ => a _, fun _ => b _, fun _ h => k _ h⟩

end DeformsCompactMaps

end OAI.Topology.VanKampen
