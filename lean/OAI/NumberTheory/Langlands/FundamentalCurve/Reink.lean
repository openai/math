module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Blot
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Reinking by a spare radix -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] [Abel E] [Abel C] {i : TFun C E}
  {p : q.Ink} {s : q.Pigment i} {a b : q.D}

variable [Measured E]

theorem revert_stroke (s' : q.Pigment i) (f : IsoA s'.B s.B)
    (g : ∀ a, Mor (s'.L a) (s.L a))
    (hg : ∀ a, g a ≫ₐ s.e a = s'.e a ≫ₐ _ ◁ₐ f.hom)
    (hl : ∀ a, len E (s'.L a) = len E (s.L a))
    (v : Stroke p s) :
    ∃ u : Stroke p s', ∀ a, (v.give a).Epic → (u.give a).Epic := by
  have iso a : (g a).IsIso := by
    have m : (g a ≫ₐ s.e a).Monic := by
      rw [hg]
      exact (s'.mono _).seq ((tLeft _).map_isIso f.hom_isIso).monic
    have r := (len E).rk_monic m.of_seq
    exact (len_faithful E).isIso_iff.mpr ⟨r, r.trans (hl a)⟩
  refine ⟨⟨v.tint ≫ₐ f.inv, fun a => v.give a ≫ₐ (iso a).iso.inv, ?_⟩,
    fun a e => e.seq (iso a).iso.inv_epic⟩
  intro a
  rw [← ((tLeft (i (q.P a))).map_isIso f.hom_isIso).cancel_right]

  rw [show (tLeft _).map f.hom = _ ◁ₐ f.hom from rfl]
  simp only [Mor.seq_assoc]
  have gi : (iso a).iso.inv ≫ₐ g a ≫ₐ s.e a = s.e a := (iso a).iso.inv_hom_seq _
  rw [← hg, gi, v.stamp, ← wl_seq, Mor.seq_assoc, f.inv_hom, Mor.seq_aid]

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    {w : ℝ} {b : Profile G} (v : Vat W U l s w b)
    {a c : W.book U}

local notation "Q" => W.quill U
local notation "S" => W.deck U

theorem revert {u : ℝ} (v' : Vat W U l s u b) (le : w ≤ u)
    [TotalKit R] (x : W.space U) :
    ∃ r : Quill.Stroke v'.ink (v.blot x), ∀ a k,
      Jet.SlopeLower (W.sheet U a) (W.printCut U a) k → l.portage b k < u → (r.give a).Epic := by
  obtain ⟨p,hp,sp⟩ := v.camp.lamp.spare x
  let α := (S).jetRad (S) l s p w u 0 b
  let d := ((S).slots l).grad p w u 0 b
  have c (a : W.book U) : α.app ((Q).U a) ≫ₐ v'.dip a = v.dip a ≫ₐ _ ◁ₐ d := by
    rw [dip, ← Mor.seq_assoc, ← α.natural, dip, Mor.seq_assoc, Mor.seq_assoc]
    congr 1
    exact v.camp.lamp.rad v.ok hp le ((Q).P a)

  let f : IsoA (v.blot x).B (v'.blot x).B := (v.camp.lamp.grad_isIso v.ok le hp sp).iso
  let g (a : W.book U) : Mor ((v.blot x).L a) ((v'.blot x).L a) :=
    x.rep.F.map (α.app ((Q).U a))
  have sq a : g a ≫ₐ (v'.blot x).e a = (v.blot x).e a ≫ₐ _ ◁ₐ f.hom := by
    unfold g
    erw [blot_e, blot_e, ← Mor.seq_assoc, ← AF.map_seq, c, AF.map_seq,
      Mor.seq_assoc, x.rep.F.mul_inv_nat, AF.map_aid, Mor.seq_assoc]
    rfl
  obtain ⟨r,hr⟩ := Quill.revert_stroke _ f g sq (by intro; rw [blot_size, blot_size]) (v'.fill x)
  exact ⟨r, fun a _ h hk => hr a (v'.fill_epic x a h hk)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat
