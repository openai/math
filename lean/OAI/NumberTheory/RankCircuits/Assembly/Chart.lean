/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Rib

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open Window

/-- Common arc mesh count. Used for shell arcs and (separately) echo strips. -/
structure Dial where
  n : ℕˢ
  large : 1 ≺ (n:ℝˢ)
  test : Testable (HFin n)

attribute [instance] Dial.test
namespace Dial

variable (D : Dial)
abbrev Arc := HFin D.n

abbrev mesh (d : ℝ) (hd : 0 < d) : Mesh where
  d := d
  hd := hd
  n := D.n
  inf := D.large
  test := D.test

abbrev shell (p : Nat.Primes) := D.mesh (logp p) (logp_pos _)

end Dial

structure Fleet (D : Dial) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) where
  rib : ∀ p ∈ S, Rib (D.shell p) (θ p)

def Fleet.tracks {D S θ} (F : Fleet D S θ) : Tracks S θ :=
  ⟨fun p hp => (F.rib p hp).rail⟩


/-- One step (low rungs on q, high rungs on r). -/
structure Chart (D : Dial) where
  q : Strip
  r : Strip
  p : PPIdx

namespace Chart

variable {D : Dial} (C : Chart D)

abbrev mesh := D.shell C.p.1

def start := max C.q.x (C.r.x - shift C.p)

def stop := min (C.q.x + C.q.ℓ) (C.r.x + C.r.ℓ - shift C.p)

lemma short : C.stop < C.start + C.mesh.d := by
  change C.stop < C.start + logp C.p.1
  cash [C.q.short,half_le_logp C.p.1] unfold [start,stop]

lemma meet : C.q.meet C.r C.p = Set.Ioc C.start C.stop := by
  ext x
  simp only [Strip.meet,Strip.band,Set.mem_ofPred,Set.mem_Ioc,start,stop]
  simp only [max_lt_iff,le_min_iff, sub_lt_iff_lt_add,le_sub_iff_add_le]
  tauto

@[internal] def rise (i : D.Arc) : ℤˢ :=
  ★[a := std C.start, d := std C.mesh.d, x := C.mesh.left i](⌈(a-x)/d⌉)

@[internal] def lo (i : D.Arc) : ℝˢ := C.mesh.left i + (C.rise i : ℝˢ)*std C.mesh.d

@[internal] def hi (i : D.Arc) := C.lo i + std (shift C.p)

@[internal] def Hit (i : D.Arc) : Prop := C.lo i + C.mesh.ℓ ≤ std C.stop

lemma hit_legal : Legal C.Hit := by legal

lemma lo_bound (i : D.Arc) : std C.start ≤ C.lo i := by
  standardize
  rw [← sub_le_iff_le_add', ← div_le_iff₀ C.mesh.hd]
  exact Int.le_ceil _

lemma contain (i : D.Arc) (h : C.Hit i) :
    (std C.q.x ≤ C.lo i ∧ C.lo i + C.mesh.ℓ ≤ std (C.q.x+C.q.ℓ)) ∧
    (std C.r.x ≤ C.hi i ∧ C.hi i + C.mesh.ℓ ≤ std (C.r.x+C.r.ℓ)) := by
  have a := C.lo_bound i
  unfold Hit at h
  unfold hi
  generalize C.lo i = x, C.mesh.ℓ = l at *
  standardize with h a
  rw [stop, le_min_iff] at h
  rw [start,max_le_iff] at a
  constructor <;> constructor <;> linarith

def x (n : ℤ) (i : D.Arc) := Rib.site (P:=C.mesh) n i

def y (n : ℤ) (i : D.Arc) := C.x n i + shift C.p

theorem interior {n : ℤ} {i : D.Arc}
    (h : C.x n i ∈ Set.Ioo C.start C.stop) :
    C.Hit i ∧ C.rise i = std n ∧
    HasSt (C.lo i) (C.x n i) ∧ HasSt (C.hi i) (C.y n i) := by
  let t := C.mesh.left i + ((std n : ℤˢ):ℝˢ) * std C.mesh.d
  have hn : HasSt ((std n : ℤˢ):ℝˢ) (n:ℝ) := by
    rw [show ((std n : ℤˢ):ℝˢ) = std (n:ℝ) by standardize; rfl]
    exact HasSt.of_std _

  have ht : HasSt t (C.x n i) :=
    (C.mesh.shadow i).add (hn.mul (HasSt.of_std _))
  rw [Set.mem_Ioo] at h
  shadow_part ℝˢ [ht] at h
  have hm : std C.start ≤ t ∧ t ≤ std C.stop := by trop only [h]
  have er : C.rise i = std n := by
    standardize with hm
    rw [Int.ceil_eq_iff,(lt_div_iff₀ C.mesh.hd),(div_le_iff₀ C.mesh.hd)]
    constructor <;> linarith [C.short]
  have el : C.lo i = t := by unfold lo; rw [er]
  rw [Hit, hi, el]
  exact ⟨by trop only [h,C.mesh.short],er,ht,ht.add (HasSt.of_std _)⟩

lemma lo_separate (i j : D.Arc) (h : i ≠ j) :
    C.lo i + C.mesh.ℓ ≤ C.lo j ∨ C.lo j + C.mesh.ℓ ≤ C.lo i := by
  have hp := (C.mesh.short).1
  have bi := C.mesh.placement i
  have bj := C.mesh.placement j
  unfold lo
  generalize C.rise i = m, C.rise j = n
  have hd : 0 < std C.mesh.d := std_strictMono C.mesh.hd
  rcases lt_trichotomy m n with lt|rfl|lt
  · left
    have k : (m:ℝˢ)+1 ≤ n := by standardize with lt; exact_mod_cast lt
    linarith only [bi,bj,mul_le_mul_of_nonneg_right k hd.le]
  · simp only [add_right_comm (_ : ℝˢ) ((m:ℝˢ)*std C.mesh.d) C.mesh.ℓ,add_le_add_iff_right]
    unfold Mesh.left
    rw [← add_one_mul, ← add_one_mul, mul_le_mul_iff_left₀ hp, mul_le_mul_iff_left₀ hp]
    standardize with h
    rcases lt_or_gt_of_ne h with l|l
    · left; exact_mod_cast (show i.val+1 ≤ j.val from l)
    · right; exact_mod_cast (show j.val+1 ≤ i.val from l)
  · right
    have k : (n:ℝˢ)+1 ≤ m := by standardize with lt; exact_mod_cast lt
    linarith only [bi,bj,mul_le_mul_of_nonneg_right k hd.le]

end Chart

namespace Layout

variable {D : Dial} {I E : Type} (L : Layout I E)

def chart (D : Dial) (e : E) : Chart D where
  q := L.slot (L.step e).low
  r := L.slot (L.step e).high
  p := (L.step e).q

variable {S : Set Nat.Primes} (h : L.Legal S)
include h

lemma slot_unique (j j' : I × Bool) (x : ℝˢ)
    (a : std (L.slot j).x < x ∧ x ≤ std ((L.slot j).x + (L.slot j).ℓ))
    (b : std (L.slot j').x < x ∧ x ≤ std ((L.slot j').x + (L.slot j').ℓ)) :
    j = j' := by
  change NSA.Transfer.Use (j = j')
  standardize with a b
  exact h.separate j j' x a b

/-- Active low arcs through one log band point at the same prime (possibly
in distinct steps) determine the same arc and step. -/
lemma low_unique (e e' : E)
    (hp : (L.step e).q.1 = (L.step e').q.1)
    (i i' : D.Arc) (ha : (L.chart D e).Hit i) (ha' : (L.chart D e').Hit i')
    (x : ℝˢ)
    (h₁ : (L.chart D e).lo i < x ∧ x ≤ (L.chart D e).lo i + (L.chart D e).mesh.ℓ)
    (h₂ : (L.chart D e').lo i' < x ∧ x ≤ (L.chart D e').lo i' + (L.chart D e').mesh.ℓ) :
    e = e' ∧ i = i' := by
  obtain ⟨a,b⟩ := (L.chart D e).contain _ ha
  obtain ⟨a',b'⟩ := (L.chart D e').contain _ ha'
  have l : (L.step e).low = (L.step e').low :=
    L.slot_unique h _ _ x ⟨a.1.trans_lt h₁.1, h₁.2.trans a.2⟩ ⟨a'.1.trans_lt h₂.1,h₂.2.trans a'.2⟩
  have p := (h.route e e' hp).2 (.inl l)
  have u : (L.step e).high = (L.step e').high := by
    apply L.slot_unique h _ _ (x + std (shift (L.step e).q))
    · refine ⟨b.1.trans_lt (add_lt_add_left h₁.1 _), le_trans (add_le_add_left h₁.2 _) ?_⟩
      rw [add_right_comm]
      exact b.2
    · rw [p]
      refine ⟨b'.1.trans_lt (add_lt_add_left h₂.1 _), le_trans (add_le_add_left h₂.2 _) ?_⟩
      rw [add_right_comm]
      exact b'.2
  have eq : e = e' := h.injective (by
    generalize L.step e = s at *
    generalize L.step e' = t at *
    cases s; cases t
    exact Step.mk.injEq .. |>.mpr ⟨p,l,u⟩)
  subst e'
  refine ⟨rfl,?_⟩
  by_contra ne
  trop only [h₁,h₂,(L.chart D e).lo_separate _ _ ne]

lemma high_unique (e e' : E)
    (hp : (L.step e).q.1 = (L.step e').q.1)
    (i i' : D.Arc) (ha : (L.chart D e).Hit i) (ha' : (L.chart D e').Hit i')
    (x : ℝˢ)
    (h₁ : (L.chart D e).hi i < x ∧ x ≤ (L.chart D e).hi i + (L.chart D e).mesh.ℓ)
    (h₂ : (L.chart D e').hi i' < x ∧ x ≤ (L.chart D e').hi i' + (L.chart D e').mesh.ℓ) :
    e = e' ∧ i = i' := by
  have a := ((L.chart D e).contain _ ha).2
  have a' := ((L.chart D e').contain _ ha').2
  have u : (L.step e).high = (L.step e').high :=
    L.slot_unique h _ _ x ⟨a.1.trans_lt h₁.1, h₁.2.trans a.2⟩ ⟨a'.1.trans_lt h₂.1,h₂.2.trans a'.2⟩
  have p : (L.chart D e).p = (L.chart D e').p := (h.route e e' hp).2 (.inr u)
  unfold Chart.hi at h₁ h₂
  apply L.low_unique h e e' hp _ _ ha ha' (x - std (shift (L.chart D e).p))
  · trop only [h₁]
  · rw [p]; trop only [h₂]
