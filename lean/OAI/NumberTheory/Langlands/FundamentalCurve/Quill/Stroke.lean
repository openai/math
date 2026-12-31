module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Pigment
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Cost of quotients

A pigment with well supply has controlled quotient lengths.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] [Abel E] [Abel C] {i : TFun C E}
  {p : q.Ink} {s : q.Pigment i} {a b : q.D}

theorem Stroke.natural (v : Stroke p s) (f : Mor a b) :
    i.map (p.L.map f) ≫ₐ v.give b = v.give a ≫ₐ s.L.map f := by
  have h : p.L.map f ≫ₐ p.e b = p.e a ≫ₐ (q.P.map f ▷ₐ p.B) := p.nat f
  apply (s.mono b).cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, s.nat, ← Mor.seq_assoc (v.give a), v.stamp, v.stamp,
    ← Mor.seq_assoc, ← AF.map_seq, h, AF.map_seq]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (i.map (_ ▷ₐ _)), i.mul_inv_nat, AF.map_aid,
    Mor.seq_assoc, wr_seq_wl, wl_seq_wr]
  rfl

theorem Stroke.expel (v : Stroke p s) (hi : i.RightExact) (f : Mor a b)
    {Z : E} (t : Mor (s.L b) Z) (ht : s.L.map f ≫ₐ t = 0) :
    ∃ (g : Mor (i (p.L.map f).range.quot) Z),
      i.map (p.L.map f).range.proj ≫ₐ g = v.give b ≫ₐ t := by
  obtain ⟨h, e⟩ := hi (p.L.map f).exact_range (p.L.map f).range.proj_epic
  exact ⟨_, h.seq_desc e _ (by rw [← Mor.seq_assoc, v.natural, Mor.seq_assoc, ht, Mor.seq_zero])⟩

variable [Measured C] [Measured E] {ρ : ℝ}

theorem Supply.tendsto_post (v : Supply s ρ) {Z : E} (t : Mor (s.L a) Z) :
    Tendsto (fun n => (len E).rk ((v.stroke n).give a ≫ₐ t)) atTop (𝓝 ((len E).rk t)) := by
  have h : Tendsto (fun n => (len E).rk ((v.stroke n).give a) + (len E).rk t - len E (s.L a))
      atTop (𝓝 ((len E).rk t)) := by
    simpa using ((v.full a).add_const ((len E).rk t)).sub_const (len E (s.L a))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr ((len E).le_rk_seq_add _ _))
    (fun n => (len E).rk_seq_le_right _ _)

theorem Supply.price (v : Supply s ρ) (hi : i.RightExact) (hl : ∀ X, len E (i X) = len C X)
    (f : Mor a b) {M : R.C} [IsTorsion M] {r : Mor (q.U b) M}
    (hx : ExactA (q.U.map f) r) (he : r.Epic)
    {Z : E} (t : Mor (s.L b) Z) (ht : s.L.map f ≫ₐ t = 0) :
    (len E).rk t ≤ ρ * R.deg M := by
  refine le_of_tendsto_of_tendsto' (v.tendsto_post t) (v.well.bill f hx he) fun n => ?_
  obtain ⟨g, hg⟩ := (v.stroke n).expel hi f t ht
  rw [← hg, ← hl]
  exact ((len E).rk_seq_le_right _ g).trans ((len E).rk_le_src g)

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
