module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Margin
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Average
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LevelTransfer
import OAI.NumberTheory.Langlands.EntropyTensorBasic

/-!
# Detector arena: testing against a patch presentation

Competitor cells are indexed by one chart for the outer catalyst,
excluding digit and including the k bin. Lemma `Arena.threat`:
a mutual-information margin on the shifted cells (including controller)
forces a price margin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {p : PatchKit ι B M}

open Lab

namespace Backdrop

structure Arena (a : Backdrop p D) where
  R : Lab finiteKit
  P : Lab finiteKit
  e : Gate a.o.C.lab (R.prod (D.lab.prod P))
  ok : a.o.IsChart a.mark e

lemma covers (a : Backdrop p D) : a.o.Covers (p.box.outer p.σ B) a.mark :=
  a.model.covers le_rfl a.le

lemma arena (a : Backdrop p D) : Nonempty (Arena a) := by
  obtain ⟨_, _, _, he⟩ := a.covers.exists_chart a.valid
  exact ⟨⟨_, _, _, he⟩⟩

namespace Arena
variable {a : Backdrop p D} {Λ : Lab finiteKit} {c : a.Cast Λ}
  (s : Arena a) (t : Placement c)

abbrev cells := p.box.hot.prod s.R

def cell (i : p.box.Noise) (v : M.prod t.P) : s.cells :=
  (p.box.bin (show p.box.Noise from (fun z : p.box.Noise => z - i) (t.panel.k v)), (s.e (t.panel.c v)).1)

include t in
lemma count [Subsingleton B] :
    |Real.log (Nat.card s.cells) - volumeTerm p.m a.J.J| ≤ p.b.L ^ 2 * (2 * p.b.δ) := by
  have := a.pm.mark.lattice
  change |Real.log (Nat.card (p.box.Bin × s.R)) - _| ≤ _
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, add_comm, s.ok.card a.covers,
    Box.log_card_bin]
  · exact t.accurate.side_count a.J.J a.le
  all_goals exact_mod_cast Nat.card_pos.ne'

abbrev tail (P : Lab finiteKit) :=
  (D.lab.prod s.P).prod (t.panel.U.prod P)

variable {H : Geo finiteKit} {w T : ℝ} {x : State H D.lab}

def e' (P : Lab finiteKit) :
    Gate ((M.prod t.P).prod P)
      (p.box.noise.lab.prod (s.R.prod (s.tail t P))) := by
  let d := (t.panel.e.trans (s.e.prod (.refl _))).prod (.refl P)
  exact d.trans ⟨⟨fun (((r, xs), k, u), v) => (k, r, xs, u, v),
    fun (k, r, xs, u, v) => (((r, xs), k, u), v),
    fun _ => rfl, fun _ => rfl⟩, trivial⟩

lemma exposed (P : Lab finiteKit) (v) :
    s.e' t P v =
      (t.panel.k v.1, (s.e (t.panel.c v.1)).1, (s.e (t.panel.c v.1)).2, t.panel.u v.1, v.2) :=
  rfl

open Canvas in
lemma render [Control H] (ho : p.m.smooth = none)
    (cap : Caps D x 0 T) (P : Lab finiteKit) :
    t.panel.target a.mark T x ⊗ₑ 0 =
      push (s.e' t P).symm (p.box.thermal H T ⊗ₑ anchor H s.R T ⊗ₑ
        ((x ⊗ₑ 0) ⊗ₑ 0 ⊗ₑ 0)) := by
  rw [← tile_id_eq, tile_tens, Panel.tile_target, t.plain ho,
    ← Box.W_zero, Box.W_none, tile_tens, tile_push]
  erw [s.ok.tile_signal cap]
  simp only [tile_tens]
  rw [show ∀ a b c d e f : _, a * (b * c) * (d * e) * f = d * (a * ((b * c) * (e * f))) from fun _ _ _ _ _ _ => by ac_rfl]
  rfl

variable [Subsingleton B] [RealAPI] [ReadAPI] [ThermalAPI] [ReadingComparisonResults]
 [StructuralAPI] {P Q : Lab finiteKit} {μ : ℝ}

def Challenge (q : Piece (M.prod P) Q) (μ : ℝ) : Prop :=
  ∀ (C : Lab finiteKit) (i : C → p.box.Noise)
    (j : Piece (C.prod ((M.prod t.P).prod P)) (C.prod s.cells)),
    (∀ v, j v = (v.1, s.cell t (i v.1) v.2.1)) →
    2 * μ ≤ (FinLaw.unif _).mutualInfo ((Price.extend q t.P).compl.comp (.snd ..)) j

lemma threat (ho : p.m.smooth = none)
    (g : Good H w) (cap : Caps D x 0 T)
    (q : Piece (M.prod P) Q)
    (size : Real.log (Nat.card Q) ≤ p.b.L ^ 8)
    (mi : s.Challenge t q μ) :
    (coolDir H q).busemann 0 (compress p.m a.J T x ⊗ₑ 0) ≤
      calLen w p.m a.J T x + (Price.error p.b - μ) * T * w := by
  have := g.control
  have := g.split
  have h : entropy (Price.extend q t.P).compl (t.panel.target a.mark T x ⊗ₑ 0)
      ≤ -μ * T * w := by
    rw [s.render t ho cap P, Box.thermal_eq, Box.pre_read]
    refine margin g cap.le _ _ _ ?_ ?_
    · exact (cap.lowAll.tens (lowAll_zero _ _)).tens
        ((lowAll_zero _ _).tens (lowAll_zero _ _))
    · intro C i j hj;exact mi C i j hj
  linear_combination (abs_le.mp (t.price_other g cap q size)).2 + h

end Arena
end Backdrop
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
