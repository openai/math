module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Flow
public import OAI.NumberTheory.Langlands.AffineEnd

/-!
# Coupons and deficit

Ordinary and bonus poly taps, with distinguished coupon spots.
Bonus-coupon installation deficit from current readings only occurs
in a thin wedge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

namespace Stencil

variable {J : Job} (P : Stencil J)

abbrev Lane := P.points × Bool

variable {P}

namespace Rig

variable (g : Rig P)

/-- Coupon position is independent of input or output spot. -/
def place (l : P.Lane) : Space :=
  pt (if l.2 then g.σ else 0)
    ((g.t + g.a * (2 * P.L * l.1.val)) • axis J.face)

/-- Ordinary coupon at a poly input slot. -/
def key (s : Spot) (l : P.Lane) : AffineEnd Space :=
  (g.place l, g.a * P.line s l.1 0)

/-- Coupon at output, with bonus. -/
def bonus (l : P.Lane) : AffineEnd Space :=
  (g.place l, (g.key J.last l).2 + g.scale*l.1.val)

/-- Activation fee (position zero) for a background poly root. -/
def root := g.a * J.E

lemma root_pos : 0 < g.root := mul_pos g.apos J.Epos


lemma bonus_fee (l) :
    (g.bonus l).2 =
      ((g.key J.left l).2 + J.m * (g.key J.right l).2) + g.scale*l.1.val := by
  have e := P.line_sum l.1 (fun _ => 0)
  rw [Finset.sum_const_zero, Fintype.sum_option] at e
  simp [Job.factor] at e
  dsimp [bonus,key]
  rw [e]
  ring

lemma aff_key (s l z) :
    aff (g.key s l) z =
      ((if l.2 then g.h z else 0) + g.t * J.x z.snd) + g.a * P.line s l.1 (J.x z.snd) := by
  simp only [aff,key,place]
  rw [show z = pt z.fst z.snd from rfl, inner_pt,real_inner_smul_left]
  simp only [pt_fst,pt_snd,h,Job.x,proj,line]
  split <;> ring

lemma key_le (s l z) :
    aff (g.key s l) z ≤ g.common z + g.a * P.line s l.1 (J.x z.snd) := by
  rw [aff_key]
  apply add_le_add _ le_rfl
  exact add_le_add (by split; exact le_max_left ..; exact le_max_right ..)
    (mul_le_mul_of_nonneg_left (J.x_le _) g.tpos.le)

lemma key_poly (s l z) : aff (g.key s l) z ≤ g.poly s z :=
  (g.key_le s l z).trans (le_max_of_le_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((P.line_bar _ _ _ _ _ _ _ P.Mpos.le).trans (g.le_guards ..))
      g.apos.le)))


lemma bonus_aff (l z) :
    aff (g.bonus l) z = aff (g.key J.last l) z + g.scale*l.1.val :=
  (add_assoc ..).symm

lemma bonus_le (l z) :
    aff (g.bonus l) z ≤
      g.common z + g.a * (P.line J.last l.1 (J.x z.snd) + J.T*l.1.val) := by
  rw [g.bonus_aff,mul_add,← add_assoc]
  exact add_le_add (g.key_le ..) (mul_assoc _ _ _).le

/-- The only unclosed slit. Coordinates are normalized axial,
temperature-plane momentum. -/
def wedge (J : Job) : Set (ℝ × ℂ) :=
  {z | D z.2 = J.x z.2 ∧ J.bearing z.2 ∈ J.home ∧ 1 < D z.2 ∧ D z.2 < J.Q ∧
    |z.1| ≤ (1+2*J.ε) * D z.2}

/-- Installation deficit bound. -/
def flag (J : Job) : ℝ × ℂ → ℝ := (wedge J).indicator (fun z => |z.1|)

def deficit (z : Space) := g.scale * flag J (g.u z, z.snd)

lemma deficit_nonneg (z) : 0 ≤ g.deficit z :=
  mul_nonneg g.scale_pos.le (indicator_nonneg (f := fun z : ℝ × ℂ => |z.1|)
    (fun _ _ => abs_nonneg _) _)

/-- Auxiliary poly-heating coupons for a finite-max presentation. -/
def extras (s : Spot) : Finset (AffineEnd Space) :=
  Classical.epsilon (fun es => ∃ hn, ∀ z, g.poly s z = es.sup' hn (fun e => aff e z))

abbrev Leg (s : Spot) := P.Lane ⊕ ↥(g.extras s)

def coupon (s : Spot) : g.Leg s → AffineEnd Space :=
  Sum.elim (g.key s) Subtype.val

variable {s : Spot}

lemma extras_spec (hs : J.Fit s) :
    ∃ hn, ∀ z, g.poly s z = (g.extras s).sup' hn (fun e => aff e z) :=
  Classical.epsilon_spec (g.convex_poly hs).exists_finset_aff

lemma coupon_le (hs : J.Fit s) (i : g.Leg s) (z) :
    aff (g.coupon s i) z ≤ g.poly s z := by
  cases i with
  | inl l => exact g.key_poly ..
  | inr j =>
    obtain ⟨_,h⟩ := g.extras_spec hs
    rw [h]
    exact Finset.le_sup' (fun e => aff e z) j.property

lemma le_coupon (hs : J.Fit s) (z) :
    ∃ i : g.Leg s, g.poly s z ≤ aff (g.coupon s i) z := by
  obtain ⟨hn,h⟩ := g.extras_spec hs
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' hn (fun e => aff e z)
  exact ⟨.inr ⟨i,hi⟩,((h z).trans e).le⟩

lemma coupon_nonpos (hs : J.Fit s) (i : g.Leg s) : (g.coupon s i).2 ≤ 0 := by
  simpa [g.poly0 hs] using g.coupon_le hs i 0

end Rig
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
