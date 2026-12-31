module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Bookmark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris

/-!
# Label key
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space uBranch isoJet

variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]

namespace Badge

lemma key_slip (b : Badge S A) (t l : ℕ∞) (i : R.I) :
    (key ..).app ((b.slip t l).1 i) =
      ofGauge t (latSpace.std _ _ _ _) (ghostGauge.rat (b.g i))⁻¹ := by
  let d := (b.mark i).ticket
  have e := ofGauge_fullGauge d.val.2.2
  have j : (fullGauge ..).app d.val.2.2 = (ghostGauge.rat (b.g i))⁻¹ :=
    inv_eq_iff_eq_inv.mp (b.mark i).marker_ticket
  rw [j, key_src] at e
  change (isoJet.lower le_top).app d.val.2.2 = _
  rw [← e, lower_ofGauge]

end Badge

namespace Eon.Valid
variable {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I) (b : Badge S A)

lemma key_labelPage :
    (key ..).app (h.labelPage i b) =
      ofGauge q.t (latSpace.std _ _ _ _) (ghostGauge.rat (b.g i))⁻¹ :=
  b.key_slip ..

lemma result_labelPage : (result ..).app (h.labelPage i b) = b.pole.1 i :=
  congrArg (fun z => z.1 i) (b.result_slip (t := q.t) (m := q.m))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid
