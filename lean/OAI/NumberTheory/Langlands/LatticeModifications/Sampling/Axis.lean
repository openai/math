module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.DryFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ReadyDesk
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-! # Projection axes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}

abbrev Tail (O : Layer S) (d j : ℕ) := Fin (O.count d - j)

abbrev Dial (O : Layer S) (d j : ℕ) := Option (Fin j ⊕ Tail O d j)

def wheel {ι κ A : Type*} (t : A) (f : ι → A) (g : κ → A) :
    Option (ι ⊕ κ) → A
  | none => t
  | some (.inl i) => f i
  | some (.inr i) => g i

lemma wheel_map {ι κ A B : Type*} (φ : A → B) (t : A) (f : ι → A) (g : κ → A) :
    wheel (φ t) (φ ∘ f) (φ ∘ g) = φ ∘ wheel t f g := by
  ext (_|(_|_)) <;> rfl

def Face.dial (p : Face H) {j} (h : j ≤ d) (extra : Tail O d j → p.A) :
    Dial O d j → p.A := wheel p.clock (p.wire.head h) extra

structure Axis (H : Hasse s d) {j} (h : j ≤ d) extends Face H where
  extra : Tail O d j → toFace.A
  spray : Nozzle (toFace.dial h extra)

namespace Axis

def coords {j} {h : j ≤ d} (a : Axis H h) :=
  a.dial h a.extra

variable [ChartDimAPI R.k] [SprayAPI R.toGround] [NeZero O.level]
    (v : Y.Firm d) (P : H.Proper (S.overhead O.level))
include v P

lemma site {j} (h : j ≤ d) (z : Y.special.space R.home)
    (hz : point z ⊥ ∈ (H.step j).set) :
    ∃ a : Axis H h, ptMap Y.spIncl (point z ⊥) ∈ a.range := by
  obtain ⟨p,x,e,c⟩ :
      ∃ (p : Face H) (x : p.A ⟶ R.home), p.point x = Y.spIncl.app z ∧ CapAt (pin x)
        (cutBy {q | p.clock ∈ q.asIdeal} (p.wire.head h)) (O.count d - j) := by
    obtain ⟨p,x,e⟩ := Face.exists_face H v (Y.spIncl.app z)
    obtain ⟨w,c⟩ := p.trim P v (pin x) h
    exact ⟨⟨p.toPane,w⟩,x,e,c⟩
  have := p.noeth
  obtain ⟨extra,g,c⟩ := c.slice (pin_max x) (isClosed_cutBy p.closed_clock _)
  obtain ⟨t,l⟩ := p.step_values v P x e h hz
  obtain ⟨r,n,nz⟩ := Nozzle.exists_away (f := p.dial h extra) x (by
    rintro (_|(i|i))
    · exact t
    · exact l i
    · exact g i) (by
      rintro q ⟨_,m⟩
      exact c q ⟨⟨m none,fun i => m (.some (.inl i))⟩,fun i => m (.some (.inr i))⟩)
    p.chart.domain (by
      have le : j ≤ O.count d := h.trans (Nat.le_add_left ..)
      simpa [Dial,Tail,Nat.card_eq_fintype_card,Nat.add_sub_of_le le] using p.pure v)
  obtain ⟨b,f⟩ := exists_liftAway r x (isUnit_iff_ne_zero.mpr n)
  let φ : p.A ⟶ (p.away r).A := toAway r
  have eq : (p.away r).dial h (φ ∘ extra) = φ ∘ p.dial h extra := by
    ext (_|(i|i))
    · exact (p.clock_eq φ).symm
    · rfl
    · rfl
  have nr : Nonempty (Nozzle ((p.away r).dial h (φ ∘ extra))) := by rw [eq]; exact nz
  obtain ⟨N⟩ := nr
  refine ⟨⟨p.away r,_,N⟩,pin b,?_⟩
  rw [ptMap_point, ←e]
  change point (Y.space.map (toAway r) p.x) (primeMap b ⊥) = _
  rw [← point_map b _ ⊥,← Y.space.map_comp,f]
  rfl

lemma bank {j} (h : j ≤ d) :
    ∃ K : Set (Axis H h), K.Finite ∧
      ∀ z ∈ (H.step j).set, ∃ a ∈ K, ptMap Y.spIncl z ∈ a.range := by
  have cov (z) (hz : z ∈ (H.step j).set) :
      ∃ a : Axis H h, ptMap Y.spIncl z ∈ a.range := by
    obtain ⟨x,g⟩ := v.sp.exists_ratPt isClosed_closure.isLocallyClosed
      (show (closure ({z} : Set _)).Nonempty from
        ⟨z,subset_closure (Set.mem_singleton _)⟩)
    have k := specializes_iff_mem_closure.mpr g
    obtain ⟨a,ha⟩ := site v P h x (k.mem_closed (H.step j).closed hz)
    exact ⟨a,(k.map (continuous_ptMap _)).mem_open a.isOpen_range ha⟩
  have := Pane.compact v.sp
  obtain ⟨K,c⟩ := (H.step j).closed.isCompact.elim_finite_subcover _
    (fun a : Axis H h => a.isOpen_range.preimage (continuous_ptMap Y.spIncl))
    (fun z hz => Set.mem_iUnion.mpr (cov z hz))
  refine ⟨_,K.finite_toSet,fun z hz => ?_⟩
  obtain ⟨a,i,e⟩ := Set.mem_iUnion₂.mp (c hz)
  exact ⟨a,i,e⟩

end Axis

def Axled (B : Set (Face H)) : Prop :=
  ∀ j, ∀ h : j ≤ d, ∀ z ∈ (H.step j).set,
    ∃ a : Axis H h, a.toFace ∈ B ∧ ptMap Y.spIncl z ∈ a.range

lemma Axled.covered {n} {B : Set (Face H)} (k : Axled B) (P : H.Proper n) : Covered B := by
  intro z hz
  obtain ⟨a,e⟩ := k 0 (Nat.zero_le _) z (P.start.symm ▸ hz)
  exact ⟨_,e⟩

lemma axled_exists [ChartDimAPI R.k] [SprayAPI R.toGround] [NeZero O.level]
    (v : Y.Firm d) (P : H.Proper (S.overhead O.level))
    {B₀ : Set (Face H)} (fin : B₀.Finite) :
    ∃ B, B₀ ⊆ B ∧ B.Finite ∧ Axled B := by
  choose K f g using fun j : Fin (d+1) => Axis.bank v P (Nat.le_of_lt_succ j.isLt)
  refine ⟨_,Set.subset_union_left,fin.union (Set.finite_iUnion fun j => (f j).image Axis.toFace),?_⟩
  intro j h z hz
  obtain ⟨a,i,e⟩ := g ⟨j,by omega⟩ z hz
  exact ⟨a,.inr (Set.mem_iUnion.mpr ⟨_,a,i,rfl⟩),e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
