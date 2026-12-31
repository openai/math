module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Pass.BillBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PriceBill

/-!
# Paying by cable bill

Apply the teller formalism to determinant-defined fees. We separate out
the Frobenius operation on fees as an interface. Given the calculation
on a single panel, we get the expected prices exactly (in rational Picard),
also for dual cables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open CategoryTheory AG
open scoped TensorProduct

namespace Cable

/-- Fee transforms by inverse q under back-translation. -/
class BackAPI (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] : Prop where
  post [PerfectRing k p]
    {X : Space k} {G : GD X} [PerfectLocal p X] [PerfectLocal p G.arr]
    {n : ℕ} {E : Type} {a b : Socket p G n E} {v : Pass a b} {i : ℕ}
    (hv : v.Narrow i) (σ : Equiv.Perm E) (D : ℕ) (e : E) :
    (v.back σ D).post e = ((p : ℚ)^D)⁻¹ • v.post (σ e)

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} {G : GD X} [PerfectLocal p X] [PerfectLocal p G.arr]
  {n : ℕ} {E : Type} [Fintype E] {σ : Equiv.Perm E} {D i j : ℕ}

section
variable [RelPicAPI p k]

lemma bill_pull {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
    {z : Cable p G n E σ D} (hz : z.Narrow i) {f : Y ⟶ X} (u : H.Map G f) :
    (z.pull u).bill = EPic.pullQ u z.bill := by
  rw [bill, bill, map_smul]
  exact congrArg (_ • ·) (Pass.Narrow.fee_pull hz u)

lemma bill_one : (1 : Cable p G n E σ D).bill = 0 := by
  rw [bill, Pass.Narrow.fee_zero narrow_one, smul_zero]

end

variable [BackAPI p k]

lemma Pass.Narrow.fee_back {a b : Socket p G n E} {v : Pass a b} (hv : v.Narrow i)
    (σ : Equiv.Perm E) (D : ℕ) :
    (v.back σ D).fee = ((p : ℚ)^D)⁻¹ • v.fee := by
  simp only [fee, BackAPI.post hv]
  rw [← Finset.smul_sum, Equiv.sum_comp σ v.post]

variable [RelPicAPI p k]

def teller : Teller p G n E (ℚ ⊗[ℤ] EPic G) where
  val v := v.fee
  zero hv := hv.fee_zero
  comp hv hw := hv.fee_comp hw
  back hv := hv.fee_back

lemma bill_place {z : Cable p G n E σ D} {a : Socket p G n E}
    {u : Pass z.socket a} (hz : z.Narrow i) (hu : u.Narrow j) (hD : D ≠ 0) :
    (z.place u).bill = z.bill - u.fee :=
  teller.bill_place hz hu hD

lemma bill_roll {z : Cable p G n E σ 1} (hz : z.Narrow i) (hD : D ≠ 0) :
    (z.roll D).bill = z.bill :=
  teller.bill_roll hz hD

end Cable

namespace Wall

/-- Price calculation on single-panel moves at full level. -/
class PanelBillAPI (R : Roster) : Prop where
  edge (S : Shape R) (i : R.I) (j : (S.profile i).Panel) :
    (S.edgePass i j).fee =
      - EPic.pullQ (S.forgetMap le_top) (S.panelPrice ⟨i, j⟩)
  dual (S : Shape R) (i : R.I) (j : (S.profile i).Panel) :
    (S.edgePass i j).dual.fee =
      - EPic.pullQ (S.forgetMap le_top) (S.panelPrice ⟨i, j⟩)

namespace Shape
open Cable

variable {R : Roster} (S : Shape R)
  [PerfectLocal R.p (S.atlas ⊤)] [PerfectLocal R.p (S.gd ⊤).arr]
  [RelPicAPI R.p R.k] [BackAPI R.p R.k] [PanelBillAPI R]
  (i : R.I) (v : (S.profile i).Vertex) (j : (S.profile i).Aux)

lemma bill_vertexCable :
    (S.vertexCable i v).bill = EPic.pullQ (S.forgetMap le_top) (S.vertexPrice i v) :=
  S.teller_vertexCable i teller _ (fun j => PanelBillAPI.edge S i (.inl j)) v

lemma bill_vertexCable_dual :
    (S.vertexCable i v).dual.bill = EPic.pullQ (S.forgetMap le_top) (S.vertexPrice i v) :=
  S.teller_vertexCable i teller.mate _ (fun j => PanelBillAPI.dual S i (.inl j)) v

lemma bill_auxCable :
    (S.auxCable i j).bill = EPic.pullQ (S.forgetMap le_top) (S.auxPrice i j) :=
  S.teller_auxCable i _ j teller (PanelBillAPI.edge S i (.inr j))

lemma bill_auxCable_dual :
    (S.auxCable i j).dual.bill = EPic.pullQ (S.forgetMap le_top) (S.auxPrice i j) :=
  S.teller_auxCable i _ j teller.mate (PanelBillAPI.dual S i (.inr j))

end Shape
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
