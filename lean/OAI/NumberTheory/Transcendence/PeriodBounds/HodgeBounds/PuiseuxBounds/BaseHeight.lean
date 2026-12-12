module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.LowerBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Convergence
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Arc

/-!
# Dropping the base-height cost

At infinity without motion we can get better control.
Combines the fixed-level estimate with a full-radius archimedean
theorem via Puiseux.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open MarkedSystems Arith Real LaurentSeries

section

variable {R E : Type} [CommRing R] [CommRing E] {d : ℝ}

lemma ready {p : R →+* ℂ⸨X⸩} :
    FloatsAll p d ↔ Puiseux.Ready p (exp (-d)) := by
  refine ⟨fun h y _ hx le => (h y ⟨hx,le⟩).hasSum, ?_⟩
  intro h y x hx
  rw [reads_iff]
  exact ⟨fun g => (hx.1 g).elim, (h y hx.1 hx.2).summable.norm⟩

variable [Algebra R E] [Module.Finite R E] [Algebra.Etale R E]

/-- Full archimedean radius. -/
public lemma arch_lift {a : Option Nat.Primes} (ha : a = none)
    {p : E →+* (completedAt a)⸨X⸩}
    (h : FloatsAll (p.comp (algebraMap R E)) d) : FloatsAll p d := by
  subst a
  let s : Puiseux.Setting R := ⟨p.comp (algebraMap R E), 0⟩
  have b : Puiseux.Branch s 1 p := by intro y; simp [s]
  exact ready.mpr (by simpa [Puiseux.rootRad] using b.ready (exp_pos _) (ready.mp h))

end

variable {A : Type} [CommRing A] {C : PuncturedLineData A} {c : A} {e : ℕ+}

section

open Polynomial

public lemma Thread.still {K : Type} [Field K] {b : A →+* K} {u : K} {p}
    (h : Thread none C c b e u p) :
    (∀ y, p (algebraMap A C.B y) = HahnSeries.C (b y)) ∧
    p C.w = HahnSeries.C (b c) + HahnSeries.single (e.val : ℤ) 1 := by
  have eq : turn none b e u = PowerSeries.C.comp b := (turn_spec none b e u).moves
  simp [h.base,h.line,eq,ladle_C]

lemma tracks {a : Option Nat.Primes} (ha : a = none) {d : ℝ}
    {b : A →+* completedAt a} {u} {p}
    (h : Thread none C c b e u p)
    (avoid : ∀ x, Deep d x → ∀ y ∈ C.holes, b c + x ^ e.val - b y ≠ 0) :
    FloatsAll p d := by
  subst a
  let q := fun z : punctured (exp (-d)) =>
    C.ptHom b (b c + z.val ^ e.val)
      (fun y hy => isUnit_iff_ne_zero.mpr (avoid z z.property y hy))
  refine ready.mpr (Puiseux.Tracks.ready (x := q) ?_)
  refine Puiseux.tracks_localization (.powers C.divisor) (Puiseux.tracks_poly ?_ ?_)
  · intro z y
    change HasSumAt (p (algebraMap A C.B y)) _ (q z (algebraMap A C.B y))
    rw [h.still.1, show q z (algebraMap A C.B y) = b y from C.ptHom_base ..]
    exact HasSumAt.C _
  intro z
  change HasSumAt (p C.w) _ (q z C.w)
  rw [h.still.2]
  unfold q
  rw [C.ptHom_w]
  exact (HasSumAt.C _).add (by simpa using HasSumAt.single (z := z.val) (e.val : ℤ) 1)

end
/-- Clear depth cost in the exceptional case. -/
def clear (i : Site C c) := 1 + chord C c i.b i.v

lemma clear_nn (i : Site C c) : 0 ≤ clear i :=
  add_nonneg zero_le_one chord_nn

lemma gap {i : Site C c} {x : i.field}
    (e : ℕ+) (hx : Deep (clear i) x)
    {y : A} (hy : y ∈ C.holes) :
    i.base c + x ^ e.val - i.base y ≠ 0 ∧
    ‖(i.base c + x ^ e.val - i.base y)⁻¹‖ ≤ exp (clear i + e.val * depth x) := by
  have dn := (clear_nn i).trans hx.le_depth
  by_cases h : c = y
  · subst y
    rw [add_sub_cancel_left,norm_inv,norm_pow]
    refine ⟨pow_ne_zero _ hx.1,
      le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_left (clear_nn i)))⟩
    rw [depth,mul_neg,exp_neg,exp_nat_mul,exp_log (norm_pos_iff.mpr hx.1)]
  set D := chord C c i.b i.v
  set z := i.base c - i.base y
  have ne : z ≠ 0 :=
    sub_ne_zero.mpr (fun eq => i.clean _ hy h (i.v.cHom.injective eq))
  have far : exp (-D) ≤ ‖z‖ := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (norm_pos_iff.mpr ne), ← norm_inv]
    unfold z Site.base
    rw [RingHom.comp_apply,RingHom.comp_apply,← map_sub,← map_inv₀]
    exact (toll_value ..).trans (exp_le_exp.mpr (chord_fee hy))
  rw [add_sub_right_comm]
  have farther : 2 * exp (-clear i) ≤ ‖z‖ := by
    refine (mul_le_mul_of_nonneg_right twin (exp_nonneg _)).trans ?_
    rw [← exp_add, show 1 + - clear i = -D by unfold clear D; ring]
    exact far
  have near : ‖x ^ e.val‖ < exp (-clear i) := by
    rw [norm_pow]
    have sm : ‖x‖ ≤ 1 := by simpa using (hx.mono (clear_nn i)).2.le
    exact (pow_le_of_le_one (norm_nonneg _) sm e.pos.ne').trans_lt hx.2
  have lo : exp (-clear i) ≤ ‖z + x ^ e.val‖ := by
    have := norm_sub_le (z + x ^ e.val) (x ^ e.val)
    rw [add_sub_cancel_right] at this
    linarith
  have pos := (exp_pos _).trans_le lo
  refine ⟨norm_pos_iff.mp pos, ?_⟩
  rw [norm_inv, inv_le_comm₀ pos (exp_pos _), ← exp_neg]
  exact le_trans (exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (by positivity)))) lo

lemma window {i : Site C c} (hv : i.v.base = none)
    {p} (h : i.Threads none e p) : FloatsAll p (clear i) :=
  tracks hv h (fun _ hx _ hy => (gap e hx hy).1)

@[expose] public section

def tasting {I : Type} (s : I → Site C c)
    (x : ∀ j, (s j).field) (h : ∀ j, 0 ≤ depth (x j)) :
    Floor A (fun j => (s j).v) where
  b j := (s j).b
  extra j := chord C c (s j).b (s j).v + depth (x j)
  nonneg j := add_nonneg chord_nn (h j)

lemma tasting_base {I : Type} (s : I → Site C c)
    (x : ∀ j, (s j).field) (h) (U : Finset A) (j : I) :
    (tasting s x h).base U j = (s j).basic U + depth (x j) :=
  (add_assoc ..).symm

end

namespace HeightComparison

structure Setting (C : PuncturedLineData A) (c : A) (e : ℕ+) where
  i : Site C c
  arch : i.v.base = none
  p : C.B →+* i.field⸨X⸩
  h : i.Threads none e p
  x : i.field
  deep : Deep (clear i) x

variable (j : Setting C c e)

lemma dn : 0 ≤ depth j.x := (clear_nn _).trans j.deep.le_depth

abbrev tray : Floor A (fun j : Setting C c e => j.i.v) :=
  tasting Setting.i Setting.x dn

def eval : C.B →+* j.i.field :=
  (window j.arch j.h).atPt j.deep

lemma eval_base (y : A) :
    eval j (algebraMap A C.B y) = j.i.base y := by
  rw [eval, FloatsAll.atPt_apply, Thread.still j.h |>.1, here_C]

lemma eval_w :
    eval j C.w = j.i.base c + j.x ^ e.val := by
  rw [eval, FloatsAll.atPt_apply, Thread.still j.h |>.2,
    here_add (reads_C _) (floats_single _ _ j.deep)]
  simp

lemma room : clear j.i + e.val * depth j.x ≤
    e.val * tray.base ∅ j := by
  rw [tray,tasting_base,mul_add]
  have eq : j.i.basic ∅ = clear j.i := by simp [Site.basic,start,clear,Emb.arch,j.arch]
  rw [eq]
  gcongr
  exact le_mul_of_one_le_left (clear_nn _) (by exact_mod_cast e.pos)

open Polynomial

lemma paid (y : C.B) :
    Paid tray.purse (fun j : Setting C c e => eval j y) := by
  let f := fun j : Setting C c e => (eval j).comp (algebraMap (Polynomial A) C.B)
  have cf j a : f j (Polynomial.C a) = j.i.base a := eval_base ..
  have wf j : f j X = j.i.base c + j.x ^ e.val := eval_w ..
  refine Paid.away C.divisor eval (Paid.poly f ?_ ?_) ?_ y
  · intro a
    simp_rw [cf]
    exact tray.paid a
  · simp_rw [wf]
    refine Paid.add (tray.paid c) ((Paid.small ?_).pow _)
    intro j
    simpa using (j.deep.mono (clear_nn _)).2.le
  · change Paid tray.purse (fun j => (f j C.divisor)⁻¹)
    simp_rw [PuncturedLineData.divisor, map_prod, ← Finset.prod_inv_distrib, map_sub, cf, wf]
    refine Paid.prod (fun z hz => ⟨_, tray.scale (tray.ok ∅) e.val, fun j => ?_⟩)
    exact (gap e j.deep hz).2.trans (exp_le_exp.mpr (room j))

lemma cost (c : A) (e : ℕ+) (y : C.B) :
    ∃ (M : ℕ) (T : Finset A), ∀ (i : Site C c), i.v.base = none →
      ∀ {p}, i.Threads none e p → ∀ {x : i.field}, Deep (clear i) x →
        ‖here (p y) x‖ ≤ exp (M * (i.basic T + depth x)) := by
  obtain ⟨a,ha,k⟩ := paid (c := c) (e := e) y
  obtain ⟨M,T,_,h⟩ := ha.2
  refine ⟨M,T,fun i arch p hp x hx => ?_⟩
  let j : Setting C c e := ⟨i,arch,p,hp,x,hx⟩
  apply (k j).trans
  rw [exp_le_exp]
  exact (h j).trans (by rw [tray,tasting_base])

end HeightComparison

variable {m : Option (Sheet A)}

@[expose] public section

def bill (m : Option (Sheet A)) (C : PuncturedLineData A) (c : A) (T : Finset A)
    (b : A →+* qbar) (v : Town) :=
  (if m.isNone && v.base.isNone then v.arch 1 else start T b v) +
    chord C c b v

lemma bill_nn {T : Finset A} {b} {v} : 0 ≤ bill m C c T b v := by
  apply add_nonneg _ chord_nn
  split
  · exact lamp _
  exact start_nn

lemma bill_le {T : Finset A} {b} {v} :
    bill m C c T b v ≤ start T b v + chord C c b v := by
  unfold bill
  split
  · gcongr; exact warm
  exact le_rfl

end

lemma routine (i : Site C c) (T : Finset A) (N : ℕ) (pos : 0 < N) :
    (N * i.basic T ≤ N * bill m C c T i.b i.v) ∨
    (m = none ∧ i.v.base = none ∧ clear i ≤ N * bill m C c T i.b i.v) := by
  unfold bill
  split
  next h =>
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    refine Or.inr ⟨h.1,h.2,?_⟩
    rw [show i.v.arch 1 = 1 by simp [Emb.arch,h.2]]
    exact le_mul_of_one_le_left (clear_nn i) (by exact_mod_cast pos)
  exact Or.inl le_rfl

public theorem heightComparison [Puiseux.RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (m : Option (Sheet A)) {G : Type} [Group G] [Finite G]
    (F : Torsor C.B G) (he : Pitch C c G e) :
    ∃ (N : ℕ) (T : Finset A), 0 < N ∧ Stores m c F e (fun i => N * bill m C c T i.b i.v) := by
  classical
  obtain ⟨N,T,pos,r⟩ := cellar m F he
  refine ⟨N,T,pos,r.exists_strand, ?_, ?_⟩
  · intro i p hp
    rcases routine (m := m) i T N pos with l | ⟨rfl,a,l⟩
    · exact (r.floats i hp).mono l
    exact arch_lift a ((window a hp).mono l)
  intro y
  obtain ⟨M,S,k⟩ := r.cost y
  obtain ⟨L,U,j⟩ := HeightComparison.cost c e y
  refine ⟨max M L,S ∪ U,fun i p hp x hx => ?_⟩
  have dn : 0 ≤ depth x := (mul_nonneg (Nat.cast_nonneg _) bill_nn).trans hx.le_depth
  rcases routine (m := m) i T N pos with l | ⟨rfl,a,l⟩
  · apply (k i hp (hx.mono l)).trans
    have := i.nn S
    gcongr
    · exact le_max_left ..
    exact i.mono Finset.subset_union_left
  · apply (j i a hp (hx.mono l)).trans
    have := i.nn U
    gcongr
    · exact le_max_right ..
    exact i.mono Finset.subset_union_right

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
