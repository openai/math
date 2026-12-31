module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Balance.EdgeBalance
public import OAI.NumberTheory.Langlands.Subrank.Corridor
public import OAI.NumberTheory.Langlands.Profile.Splits.Wedge
import Mathlib.Tactic.Linarith

/-!
# The two-filtration matching lemma

One test at a time, on an arbitrary modular lattice pair with subranks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open Filter

variable {G : Type*} [Nonempty G] [TopologicalSpace G] [MeasurableSpace G]
variable {W Λ : Type*} [Lattice W] [BoundedOrder W] [Lattice Λ]
variable (r : Subrank W) (s : Subrank Λ)
variable (D : W → Λ) (X : Λ) (Y : TimeGroup G → Λ)

structure Panel (A : Profile G → Prop) (F : Profile G → W) : Prop where
  splits : Profile.Splits A
  zero : A 0
  anti : Antitone F
  top : F 0 = ⊤
  small (z) (ε : ℝ) : 0 < ε → ∀ᶠ i in Profile.edge A z,
    s.corridor X (Y z) (D (F i.2)) (D (F i.1)) ≤ (r (F i.1) - r (F i.2)) * ε

variable (h : ℝ) (d : TimeGroup G → TimeGroup G → ℝ)

/-- Geometry of the cylinder comparison used in panel refinement. -/
structure PanelGeometry : Prop where
  mono : Monotone D
  inf (u v) : D (u ⊓ v) = D u ⊓ D v
  sup (u v) : D (u ⊔ v) = D u ⊔ D v
  rank (z u) : s (Y z ⊓ D u) = h * r u
  lower (z z' u v) : d z z' * r.gap u v ≤ s.corridor (Y z) (Y z') (D v) (D u)

namespace PanelGeometry

variable [IsModularLattice Λ] {r s D X Y h d}
variable (g : PanelGeometry r s D Y h d)
include g
variable {A B : Profile G → Prop} {F H : Profile G → W}
variable (p : Panel r s D X Y A F) (q : Panel r s D X Y B H)
variable {a b c e : Profile G} {z z' : TimeGroup G} {k : ℝ}

local notation "δ" => Balance.deviation r s D h X

include p in
theorem tight (ha : A a) :
    δ ⊤ = δ (F a) ∧ ∀ v, F a ≤ v → δ v ≤ δ ⊤ := by
  obtain ⟨eq,below⟩ := Balance.of_edge r s D h X g.mono g.inf F p.splits p.anti
    (fun z ε he => by
      filter_upwards [Profile.edge_valid A z,p.small z ε he] with i hi hi'
      rw [s.corridor_grade _ _ (g.mono (p.anti hi.2.2))] at hi'
      exact ⟨Y z,g.rank z,hi'⟩)
    p.zero ha bot_le
  rw [p.top] at eq below
  rw [← eq] at below
  exact ⟨eq,fun v lo => below v lo le_top⟩

variable (cap : ∀ v, Balance.deviation r s D h X v ≤ Balance.deviation r s D h X ⊤)
include cap

omit [Nonempty G] [TopologicalSpace G] [MeasurableSpace G] in
theorem lattice {u v} (hu : δ ⊤ = δ u) (hv : δ ⊤ = δ v) :
    δ ⊤ = δ (u ⊔ v) ∧ δ ⊤ = δ (u ⊓ v) ∧
      s.gap ((X ⊔ D u) ⊓ D v) (X ⊓ D v ⊔ D u) = 0 := by
  have e := Balance.supermod r s D h X g.mono g.inf u v
  have i : δ ⊤ = δ (u ⊔ v) := by linarith only [cap (u ⊓ v),cap (u ⊔ v),e,hu,hv]
  have j : δ ⊤ = δ (u ⊓ v) := by linarith only [cap (u ⊓ v),i,e,hu,hv]
  refine ⟨i,j,?_⟩
  have k : δ u + δ v = δ (u ⊔ v) + δ (u ⊓ v) := by rw [← hu,← hv,← i,← j]
  unfold Balance.deviation at k
  rw [s.gap_twist, ← g.sup, ← g.inf]
  linarith only [k,congrArg (h * ·) (r.mod u v)]

include p q

local notation "m" a:arg b:arg c:arg e:arg => r.common (F b) (F a) (H e) (H c)
local notation "err" z:arg a:arg b:arg c:arg e:arg =>
  s.corridor X (Y z) (D (F b) ⊔ D (H e)) (D (F a) ⊓ D (H c))

theorem bound (ha : A a) (hb : A b) (hc : B c) (he : B e) (lo : k ≤ d z z') :
    k * m a b c e ≤ err z a b c e + err z' a b c e := by
  rw [← g.inf, ← g.sup]
  have i := (g.lattice cap (g.tight p hb).1 (g.tight q he).1).1
  have j := (g.lattice cap (g.tight p ha).1 (g.tight q hc).1).2.1
  exact (mul_le_mul_of_nonneg_right lo (r.gap_nonneg ..)).trans
    ((g.lower ..).trans (s.corridor_triangle _ _ _ (g.lattice cap i j).2.2))

variable [IsModularLattice W]

theorem single (ha : A a) (hb : A b) (ab : a ≤ b)
    (hc : B c) (he : B e) (ce : c ≤ e) (lo : ∀ z' ∈ tsupport (e-c), k ≤ d z z') :
    k * m a b c e ≤ err z a b c e := by
  refine sub_nonpos.mp (q.splits.nonpos hc he ce
    (fun c e => k * m a b c e - err z a b c e) (fun c => r (H c)) ?_ ?_ ?_)
  · rw [r.common_symm, r.common_diag, mul_zero]
    exact sub_nonpos.mpr (s.corridor_nonneg ..)
  · intro c j e _ _ _ cj je
    rw [← r.common_sum' (p.anti ab) (q.anti je) (q.anti cj), mul_add]
    linarith only [s.corridor_split_col X (Y z) (D (F b)) (D (F a))
      (g.mono (q.anti je)) (g.mono (q.anti cj))]
  · intro z' hz ε hε
    filter_upwards [Profile.edge_valid B z', q.small z' ε hε] with i hi sm
    apply sub_le_iff_le_add'.mpr
    refine (g.bound p q cap ha hb hi.1 hi.2.1 (lo z' hz)).trans (add_le_add le_rfl ?_)
    exact (s.corridor_mono _ _ le_sup_right inf_le_right).trans sm

omit cap in
theorem unmatched (full : ∃ a, A a ∧ F a = ⊥)
    (ha : A a) (hb : A b) (ab : a ≤ b) (hc : B c) (he : B e) (ce : c ≤ e)
    (pos : 0 < k) (lo : ∀ z ∈ tsupport (b-a), ∀ z' ∈ tsupport (e-c), k ≤ d z z') :
    m a b c e = 0 := by
  have cap : ∀ v, δ v ≤ δ ⊤ := by
    obtain ⟨f,hf,bot⟩ := full
    exact fun _ => (g.tight p hf).2 _ (by rw [bot]; exact bot_le)
  apply le_antisymm _ (r.gap_nonneg ..)
  apply nonpos_of_mul_nonpos_right _ pos
  refine p.splits.nonpos ha hb ab (fun a b => k * m a b c e) (fun a => r (F a)) ?_ ?_ ?_
  · rw [r.common_diag,mul_zero]
  · intro a i b _ _ _ ai ib
    rw [← r.common_sum (p.anti ib) (p.anti ai) (q.anti ce),mul_add,add_comm]
  · intro z hz ε hε
    filter_upwards [Profile.edge_valid A z,p.small z ε hε] with i hi sm
    exact (g.single p q cap hi.1 hi.2.1 hi.2.2 hc he ce (lo z hz)).trans
      ((s.corridor_mono _ _ le_sup_left inf_le_left).trans sm)

end PanelGeometry

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
