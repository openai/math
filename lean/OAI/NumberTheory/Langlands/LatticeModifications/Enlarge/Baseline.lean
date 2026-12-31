module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Readback.Authorized.Aligned
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.StrictSeeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Objective

/-!
# Baseline

Use the empty seed as baseline.
At simultaneous packet readings (domestic and strict studio)
the width eligibility conditions for vanishing match.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory _root_.Filter DG Emission Oriel WhFull Wage
open Licence

-- Keep large parameters folded.
set_option backward.isDefEq.lazyProjDelta false

open EyeYear FullTest Supply Pair.Illum

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
  {P : Bonus.Port K T} {c : Seal.Mode} {s : ℕ → ℕ}
  {π : (I → Tokens) → Prop} {e : P.Extension} {z : P.Sibling c e}


abbrev bareObjective (P : Bonus.Port K T) (c) :=
  Objective.bare P.x P.U P.F P.m c

abbrev baseline (P : Bonus.Port K T) : P.V :=
  (bareObjective P .direct).root.1

lemma baseline_wide : wide (P.key (baseline P)) = 0 := rfl

lemma baseline_ordinary : Ordinary (P.key (baseline P)) :=
  tendsto_const_nhds.congr (fun _ => (Bench.rank_unit _).symm)

lemma baseline_path [SnapLaw] (c : Seal.Mode) {b d}
    (h : P.x.Age P.U b s d P.F P.m)
    (w : Word P) (ew : wide w = 0) (o : Ordinary w) :
    ∃ i : gen P c (P.key (baseline P)) ≅ gen P c w, SeedPath i :=
  seedPath c h (baseline_wide.trans ew.symm)
    ((rate_one baseline_ordinary).trans (rate_one o).symm)

namespace StrictTester

lemma eye {σ : Stamp (studio P π)}
    {p : Posted σ (Lab.orthant P.F) c (P.A.sec c) z.seeds}
    (a : Viewer (P.F.degrees s) p)
    {u : (bareObjective P c).Scope} (i : u.Eye) (x : (stock P π).Packet)
    (eq : (bareObjective P c).label i.p = (stock P π).test.label x) :
    (reader a (baseline P)).qty x = i.w ∧
    (reader a (baseline P)).live x := by
  have h : P.F.White i.w := i.ok.live
  have q : (reader a (baseline P)).qty x = i.w := by
    rw [qty,show (baseline P).val.width = 0 from rfl,zero_add]
    change P.F.pack i.w = P.F.pack x.val.tag.width at eq
    have s : P.F.supports x.val.tag.width := x.ok.approaches.supports
    rw [← s.extend_pack,← eq,h.supports.extend_pack]
  refine ⟨q,?_⟩
  change P.F.White ((reader a (baseline P)).qty x)
  rwa [q]

end StrictTester

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
