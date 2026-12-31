module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Tip
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Horizontal
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-! Interface to the algebraic phase. The small slots project bijectively onto a unit-rank
wire called the seed. A Chart gives readings as full labels on seed pairs; these are
horizontal and continuous at short pairs. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

open Tip

section

variable {C : Ac} [Abel C] [Measured C] {X Y : C} {S : Type*} [MeasurableSpace S]

/-- Pack a partial label to the target via an interval bijection. -/
def pack (p : PMeter (Sb X) S) (f : Mor X Y)
    (mon : f.MonicOn p.carrier) (top : f.push p.carrier = ⊤) : Meter (Sb Y) S where
  cell E := f.push (p.cell E)
  measure := p.measure
  cell_empty := by rw [PMeter.cell_empty, Mor.push_bot]
  cell_univ := top
  cell_inter s t := by rw [p.cell_inter s t, mon.push_inf (p.cell_le _) (p.cell_le _)]
  cell_union s t := by rw [p.cell_union s t, Mor.push_sup]
  cell_not_meas h := by rw [p.cell_not_meas h, Mor.push_bot]
  measure_apply h := by
    rw [p.measure_apply h, (mon.mono (p.cell_le _)).rk_push, Sb.rk_bot, Sb.rk_bot]

end

abbrev seed := d.base 0
abbrev pan := d.base d.w
abbrev slit := d.g.S.shift
abbrev strip (t : ℝ) := (d.T d.w).slot (d.slit t)

abbrev packQ : Mor d.pan.gen d.seed.gen := d.Q (Nat.zero_le _)
abbrev packQ₂ : Mor (sq d.pan).gen (sq d.seed).gen := d.packQ ⊗ₐ d.packQ
abbrev packQ₃ : Mor (cube d.pan).gen (cube d.seed).gen := d.packQ ⊗ₐ d.packQ₂

abbrev strip₂ (t s : ℝ) := (d.strip t).tensor (d.strip s)
abbrev strip₃ (t s r : ℝ) := (d.strip t).tensor (d.strip₂ s r)

theorem seed_rank : d.seed.rank = 1 := by rw [d.rank]; simp

theorem square_rank : (sq d.seed).rank = 1 := by rw [rank_tensor, d.seed_rank, mul_one]

theorem slit_mass (t) : (d.slit t).mass = 1 := by rw [d.Sfull, d.size]; simp

theorem strip_rank (t) : rk (d.strip t) = 1 :=
  (d.rk_slot (d.Sfit t).le).trans (d.slit_mass t)

theorem pack_monic (t) : d.packQ.MonicOn (d.strip t) :=
  d.monicOn _ (d.Sfull t).le

theorem pack_strip (t) : d.packQ.push (d.strip t) = ⊤ :=
  eq_of_le_of_rk_ge le_top (by
    rw [(d.pack_monic _).rk_push, d.strip_rank]
    exact (Sb.rk_top d.seed.gen).trans d.seed_rank |>.le)

theorem pack_strip₂ (t s) : d.packQ₂.push (d.strip₂ t s) = ⊤ := by
  rw [Sb.push_tensor, d.pack_strip, d.pack_strip, Sb.top_tensor_top]

theorem pack_strip₃ (t s r) : d.packQ₃.push (d.strip₃ t s r) = ⊤ := by
  rw [Sb.push_tensor, d.pack_strip, d.pack_strip₂, Sb.top_tensor_top]

theorem pack_monic₂ (t s) : d.packQ₂.MonicOn (d.strip₂ t s) := by
  rw [Mor.monicOn_iff_rk, Sb.push_tensor, Sb.rk_tensor, Sb.rk_tensor,
    (d.pack_monic _).rk_push, (d.pack_monic _).rk_push]

theorem pack_monic₃ (t s r) : d.packQ₃.MonicOn (d.strip₃ t s r) := by
  rw [Mor.monicOn_iff_rk, Sb.push_tensor, Sb.rk_tensor, Sb.rk_tensor,
    (d.pack_monic _).rk_push, (d.pack_monic₂ _ _).rk_push]

def tag (t : ℝ) : Meter d.seed.Cut d.M :=
  pack ((d.T d.w).mark (d.slit t)) d.packQ
    (by rw [(d.valid _).carrier (d.Sfit t)]; exact d.pack_monic t)
    (by rw [(d.valid _).carrier (d.Sfit t), d.pack_strip])

theorem tag_cell (t E) :
    (d.tag t).cell E = d.packQ.push (((d.T d.w).mark (d.slit t)).cell E) :=
  rfl

def Short (t s : ℝ) := |s - t| ≤ d.g.r

theorem short (t) : d.Short t t := by
  rw [Short, sub_self, abs_zero]
  exact d.g.pos.le

section
variable {d} {t s : ℝ}

theorem Short.symm (h : d.Short t s) : d.Short s t := by rwa [Short, abs_sub_comm]

theorem Short.shift (h : d.Short t s) (r) : d.Short (t+r) (s+r) := by
  rwa [Short, add_sub_add_right_eq_sub]

theorem Short.close (h : d.Short t s) : d.g.Close (d.slit t) (d.slit s) :=
  d.g.close h

theorem Short.near (h : d.Short t s) : d.g.Near (d.slit t) (d.slit s) :=
  h.close.near

end

abbrev duo := sq d.seed
abbrev trio := cube d.seed
abbrev L₁ := up d.seed d.seed
abbrev L₂ := back d.seed d.seed
abbrev L₁₂ := mid.cyl d.seed
abbrev L₁₃ := last.cyl d.seed
abbrev L₂₃ := back d.seed d.duo

/-- Expression of `K(x,m) = K(y,z)` by commute plus open enclosure. -/
structure Test (m : d.M) {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    (x y z : Meter α d.M) : Prop where
  commute : z.Commute y
  enclose {F G U} (f : MeasurableSet F) (g : MeasurableSet G) (u : IsOpen U) :
    closure ((fun p : d.M × d.M => d.K p.1 p.2) '' (F ×ˢ G)) ⊆ U →
      y.cell F ⊓ z.cell G ≤ x.cell ((fun x => d.K x m) ⁻¹' U)

/-- Readings on short pairs, with coherence tests. -/
structure Chart where
  read : ℝ → ℝ → d.M → Meter d.duo.Cut d.M
  pair {t s} (ts : d.Short t s) (m) :
    d.Test m ((d.tag t).push d.L₁) ((d.tag s).push d.L₂) (read t s m)
  triple {t s r} (ts : d.Short t s) (tr : d.Short t r) (sr : d.Short s r) (m n) :
    d.Test n ((read t s m).push d.L₁₂) ((read t r m).push d.L₁₃) ((read s r n).push d.L₂₃)

  horizontal {t s} (ts : d.Short t s) (m) {F} (f : MeasurableSet F) :
    d.Horizontal d.duo (fun r => (read (t+r) (s+r) m).cell F)
  continuousOn (m) {F} (f : MeasurableSet F) :
    ContinuousOn (fun p : ℝ × ℝ => (read p.1 p.2 m).cell F)
      {p | d.Short p.1 p.2}

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
