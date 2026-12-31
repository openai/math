module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Till
public import OAI.NumberTheory.Langlands.WireSys.Clip

/-!
# Extract raw horizontal cut from vacancy

Annual algebra estimate. The extraction need not know through
which donor we'll test the result. More precisely, its padded
distance to the cash target compares even to any achieved after
embedding into the donor wire. Here the clip lemma on wires
is applied with two amplifications (needed to pad).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Foundry
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  (g : Foundry B S) {W T : WireSys B.N}

abbrev extractCash (a d : Sigils) {b} (v : B.Cuts S W b) : B.Cuts S W a :=
  W.clipTwo (g.cash a d v)

lemma extract_cash [W.Attained] (a d : Sigils) (e : W.Emb T) {b}
    (v : B.Cuts S W b) (x : B.Cuts S T a) :
    dist (g.pad d (g.extractCash a d v)) (g.cash a d v) ≤
      2 * dist (g.pad d x) (g.cash a d (e v)) := by
  rw [← g.app_cash]
  exact W.clipTwo_le (g.cash a d v) e x

end OAI.NumberTheory.Langlands.LatticeModifications.Foundry
