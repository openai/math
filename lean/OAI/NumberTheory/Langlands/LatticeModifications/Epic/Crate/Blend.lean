module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Rectangles
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.Length.Profile

/-!
# Additive payment via rectangle coupons
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Gear} {X Y Z : ∀ i, (g i).N}
variable {S : Type*} {T : Type*} {V : Type*}

namespace Crate

variable {p : Crate U g S X} {q : Crate U g T Y} {r : Crate U g V Z}
variable {E : Plate g X} {F : Plate g Y}
variable {f : ∀ i, Mor (X i ⊗ₒ Y i) (Z i)}
variable {R : S → T → V → Prop}
variable {a : S → ℝ} {b : T → ℝ} {c : V → ℝ}

lemma Healthy.volume (h : p.Healthy) (n) :
    ∃ C, 0 < C ∧ ∀ᶠ i in U.f, ∀ x ∈ (p.stall i).tier n,
      (len _).profile ((p.stall i).seed x).quot 0 ≤ C * (p.stall i).mass := by
  obtain ⟨C,hC⟩ := h.bound n
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  filter_upwards [hC] with i hi x hx
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left C _) (p.stall i).mass_pos.le)
  apply le_of_mul_le_mul_left _ (g i).g.pos
  obtain ⟨flat,bound⟩ := hi x hx
  rwa [flat.len_eq, max_eq_left (g i).g.pos.le, mul_assoc] at bound

theorem BlendAt.pays
    (h : p.BlendAt q r f R) (hp : p.Healthy) (hq : q.Healthy)
    (ea : 0 ≤ a) (eb : 0 ≤ b)
    (tick : ∀ x y z, R x y z → c z ≤ a x + b y)
    (paid : p.Pays a E) (paid' : q.Pays b F) :
    r.Pays c (fun i => (g i).c.map (f i) ((g i).g.rect (E i) (F i))) := by
  intro n ε he
  obtain ⟨m,hm⟩ := h.poses n
  obtain ⟨A,a₀,hA⟩ := hp.volume m
  obtain ⟨B,b₀,hB⟩ := hq.volume m
  obtain ⟨C,hC⟩ := h.mass
  have c₀ : 0 < C := by
    obtain ⟨i,hi⟩ := hC.exists
    exact pos_of_mul_pos_left ((mul_pos (p.stall i).mass_pos (q.stall i).mass_pos).trans_le hi)
      (r.stall i).mass_pos.le
  let θ := ε / ((A + B) * C)
  have hθ : 0 < θ := div_pos he (mul_pos (add_pos a₀ b₀) c₀)
  filter_upwards [h.width,hm,hA,hB,hC,paid m θ hθ,paid' m θ hθ] with i hw pair ai bi ci xp yp z hz
  obtain ⟨x,hx,y,hy,t,s,u⟩ := pair z hz
  have pos := (r.stall i).width_pos.le
  have add :=
    mul_le_mul_of_nonneg_left (tick _ _ _ t) pos
  rw [mul_add] at add
  nth_rw 2 [← hw.1] at add
  nth_rw 2 [← hw.2] at add
  refine (toll_rect _ _ _ _ _ (mul_nonneg (p.stall i).width_pos.le (ea _))
    (mul_nonneg (q.stall i).width_pos.le (eb _)) add (f i) s u).trans ?_
  have left := mul_le_mul_of_nonneg_left (bi y hy)
    (gap_nonneg (E i) ((p.stall i).bill a x))
  have right := mul_le_mul_of_nonneg_left (ai x hx)
    (gap_nonneg (F i) ((q.stall i).bill b y))
  refine (add_le_add
      (left.trans (mul_le_mul_of_nonneg_right (xp x hx) (mul_pos b₀ (q.stall i).mass_pos).le))
      (right.trans (mul_le_mul_of_nonneg_right (yp y hy) (mul_pos a₀ (p.stall i).mass_pos).le))
    ).trans ?_
  have recov : θ * ((A + B)*C) = ε :=
    div_mul_cancel₀ _ (mul_pos (add_pos a₀ b₀) c₀).ne'
  rw [hw.1, hw.2, ← recov]
  linear_combination
    mul_le_mul_of_nonneg_left ci
      (mul_nonneg (mul_pos hθ (add_pos a₀ b₀)).le pos)

open Palet

theorem BlendAt.right (h : p.BlendAt q r f R) (D : ∀ i, (g i).N) :
    p.BlendAt (q.wr D) (r.wr D)
      (fun i => (tAssoc ..).inv ≫ₐ f i ▷ₐ D i) R where
  width := h.width
  mass := h.mass
  poses n := by
    obtain ⟨m,u⟩ := h.poses n
    refine ⟨m,?_⟩
    filter_upwards [u] with i hi z hz
    obtain ⟨x,hx,y,hy,t,s,u⟩ := hi z hz
    refine ⟨x,hx,y,hy,t,?_,?_⟩
    · have e := ((g i).g.assoc_wr ((p.stall i).seed x) (⊤ : (g i).c.Cut (Y i)) (D i)).inv
      rw [Palet.wr_top] at e
      exact e.leads.seq (s.wr _)
    · exact ((g i).g.assoc_wr ..).inv.leads.seq (u.wr _)

/-- Image-payment criterion for a move. -/
def Earns (q : Crate U g T Y) (b : T → ℝ) (x : ∀ i, Spigot (Y i)) : Prop :=
  (∀ᶠ i in U.f, (g i).c.rank (x i).carrier = 1) ∧
  (q.wr (fun i => (x i).carrier)).Pays b (fun i => (g i).c.map (x i).val ⊤)

variable {x : ∀ i, Spigot (Y i)}

theorem BlendAt.plug_pays
    (h : p.BlendAt q r f R) (hp : p.Healthy) (hq : q.Healthy)
    (ea : 0 ≤ a) (eb : 0 ≤ b)
    (tick : ∀ x y z, R x y z → c z ≤ a x + b y)
    (paid : p.Pays a E) (earn : q.Earns b x) :
    (r.wr (fun i => (x i).carrier)).Pays c (fun i =>
      (g i).c.map (plug (x i).val (f i)) ((g i).c.wr (E i) _)) := by
  apply ((h.right _).pays hp (hq.wr earn.1) ea eb tick paid earn.2).mono
  apply Eventually.of_forall
  intro i
  rw [plug, Palet.map_seq, (g i).g.wr_eq, Gadget.map_rect, map_aid]

theorem BlendAt.carry
    (h : p.BlendAt q r f R) (hp : p.Healthy) (hq : q.Healthy) (hr : r.Healthy)
    (ea : 0 ≤ a) (eb : 0 ≤ b)
    (tick : ∀ x y z, R x y z → c z ≤ a x + b y)
    (paid : p.Pays a E) (earn : q.Earns b x)
    (room : r.Room c) {L} (full : r.Full c L) :
    r.Limit (fun i => (g i).c.fee (x i) (E i) (f i) (L i)) 0 := by
  have k := (full.wr earn.1 hr room).spans _ (h.plug_pays hp hq ea eb tick paid earn)
  unfold Below at k
  simp only [gap_eq] at k
  exact k

end Crate
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
