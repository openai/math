module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Corners
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Reach

/-!
# Dealer: sampling a whole table of period lifts as a latent coordinate

Per coarse index (outer including digit, and bin), independently select
a target period in the shift cloud. Peel with placements based on this
choice. The latent coordinate becomes available in the detector residual;
indeed the whole independent table is read, which implements a version
of MS scrambling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {p : PatchKit ι B M}

namespace Backdrop

variable (a : Backdrop p D) {σ : ℝ}

def pool : Lab finiteKit :=
  have := a.pm.mark.lattice0
  have : Finite (cloud a.J.J0 p.R) := cloud_finite
  have : Nonempty (cloud a.J.J0 p.R) := cloud_nonempty p.msg.pos.le
  Lab.ofFinite (cloud a.J.J0 p.R)

abbrev table : Lab finiteKit := Lab.ofFinite (a.Index → a.pool)

def seat (i : a.Index) :=
  (a.lift (i.1, p.corner i.2)).choose

def adjust (k : p.box.Noise) :=
  a.A'.symm (p.node (p.corner (p.box.bin k)) - p.node k)

lemma adjust_small (h : p.Round σ) (k) :
    ‖(a.adjust k).1‖ ≤ 2 * σ := by
  refine (a.upper_inv h _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← neg_sub, Prod.fst_neg, norm_neg]
  exact h.point (p.between k)

abbrev pick (z : a.deck a.table) : a.Index :=
  (z.1.1, p.box.bin z.1.2)

def die (z : a.deck a.table) : G ι B :=
  a.seat (a.pick z) + a.adjust z.1.2 + (z.2 (a.pick z)).val

def dealer (h : p.Round σ) : a.Cast a.table where
  g := a.die
  addr z := by
    refine a.add_period ?_ (z.2 (a.pick z)).property.1
    let i := a.pick z
    let k := z.1.2
    have ha : a.Has (a.seat i) (i.1, p.corner i.2) :=
      (a.lift _).choose_spec.1
    have eq :
        a.A' (a.seat i + a.adjust k) + p.node k =
          a.A' (a.seat i) + p.node (p.corner i.2) := by
      rw [map_add, adjust, AddEquiv.apply_symm_apply, add_assoc, sub_add_cancel]
    change a.Has (a.seat i + a.adjust k) (i.1, k)
    exact ⟨by change a.A' _ + p.node k ∈ _;rw [eq];exact ha.mem,
      by change a.o.q (a.A' _ + p.node k) = _;rw [eq];exact ha.eq⟩
  le z := by
    have h1 : ‖(a.seat (a.pick z)).1‖ ≤ p.R / 8 := (a.lift _).choose_spec.2
    have h2 := (z.2 (a.pick z)).property.2
    calc
      _ ≤ _ := norm_add_le ..
      _ ≤ (p.R / 8 + 2 * σ) + p.R / 4 :=
        add_le_add ((norm_add_le ..).trans (add_le_add h1 (a.adjust_small h _))) h2
      _ ≤ _ := by linarith [h.small, p.msg.pos]

namespace Placement

variable {a} {h : p.Round σ} (t : Placement (a.dealer h))

abbrev draw (v : M.prod t.P) := (t.e v).1.2
abbrev slot (v : M.prod t.P) := a.pick (t.e v).1
abbrev note (v : M.prod t.P) := (t.e v).2

def forecastBase (q : t.Q) (i : a.Index) := a.seat i + t.r q

def debt (v : M.prod t.P) :=
  ‖scaled p.σ ((p.m.m v.1).1 - ((a.die (t.e v).1).1 + (t.r (t.e v).2).1))‖

lemma debt_pos v : 0 ≤ t.debt v := norm_nonneg _

lemma debt_small : (FinLaw.unif _).expect t.debt ≤ p.b.ε := t.err

/-- Off small debt, the actual message is located in a small ball centered
according to the latent letter and some index. -/
lemma locate {v} (ok : t.debt v < 1) :
    ‖(p.m.m v.1).1 -
      (t.forecastBase (t.note v) (t.slot v) + (t.draw v (t.slot v)).val).1‖ ≤
      3 * σ := by
  rw [debt, h.norm, div_lt_one h.pos, die] at ok
  rw [show (p.m.m v.1).1 - (t.forecastBase (t.note v) (t.slot v)
      + (t.draw v (t.slot v)).val).1 =
    ((p.m.m v.1).1 - ((a.die (t.e v).1).1 + (t.r (t.e v).2).1))
      + (a.adjust (t.e v).1.1.2).1 by
        simp only [forecastBase, note, slot, draw, die, Prod.fst_add]; abel]
  refine (norm_add_le ..).trans ?_
  rw [show 3 * σ = σ + 2 * σ by ring]
  exact add_le_add ok.le (a.adjust_small h _)

end Placement
end Backdrop
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
