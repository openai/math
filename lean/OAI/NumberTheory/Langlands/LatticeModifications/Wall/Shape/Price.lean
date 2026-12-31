module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PricePath
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Band
public import OAI.NumberTheory.Langlands.AG.VDivReal

/-!
# Residual class prices

On each slot, the legs contribute negatives of panel lines, whereas
auxiliary widths contribute positively. Vertex prices give another
basis up to the wrap relation. These are priced positively for
admissible widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG
open scoped TensorProduct

variable {R : Roster} (S : Shape R)

/-- Panel class, unsigned, rational. -/
def panelPrice (j : S.Panel) : ℚ ⊗[ℤ] EPic (S.gd 1) := (1:ℚ) ⊗ₜ (S.panelLine j).cls

variable (i : R.I)

def vertexPrice (v : (S.profile i).Vertex) : ℚ ⊗[ℤ] EPic (S.gd 1) :=
  pricePath R.p (fun t => S.panelPrice ⟨i,.inl t⟩) v

def auxPrice (j : (S.profile i).Aux) : ℚ ⊗[ℤ] EPic (S.gd 1) :=
  S.panelPrice ⟨i,.inr j⟩

lemma vertexPrice_zero :
    S.vertexPrice i 0 =
      (-(R.p:ℚ)/(R.p-1)) • (∑ t, S.panelPrice ⟨i,.inl t⟩) :=
  rfl

lemma vertexPrice_succ (t : (S.profile i).Leg) :
    S.vertexPrice i t.succ =
      S.vertexPrice i t.castSucc + S.panelPrice ⟨i,.inl t⟩ :=
  pricePath_succ ..

lemma vertexPrice_cycle :
    S.vertexPrice i 0 = R.p • S.vertexPrice i (Fin.last _) :=
  pricePath_cycle _ _ (Fact.out : R.p.Prime).one_lt

/-- Real counterparts, also characterized by linearity. -/
def vertexClass (v : (S.profile i).Vertex) : EPicR (S.gd 1) :=
  pricePath R.p (fun t => EPicR.cls (S.panelLine ⟨i,.inl t⟩)) v

def auxClass (j : (S.profile i).Aux) : EPicR (S.gd 1) :=
  EPicR.cls (S.panelLine ⟨i,.inr j⟩)

lemma vertexClass_eq
    (f : (ℚ ⊗[ℤ] EPic (S.gd 1)) →ₗ[ℚ] EPicR (S.gd 1))
    (hf : ∀ x, f ((1:ℚ) ⊗ₜ x) = RealCoeff.of x)
    (v : (S.profile i).Vertex) :
    S.vertexClass i v = f (S.vertexPrice i v) := by
  rw [vertexPrice,map_pricePath]
  simp only [panelPrice,hf]
  rfl

/-- One slot's horizontal price. Negative sign on legs. -/
def slotPrice : ((S.profile i).Panel → ℝ) →ₗ[ℝ] EPicR (S.gd 1) where
  toFun w :=
    (∑ t, (-w (.inl t)) • EPicR.cls (S.panelLine ⟨i, .inl t⟩)) +
    (∑ j, w (.inr j) • S.auxClass i j)
  map_add' _ _ := by simp only [Pi.add_apply, neg_add, add_smul, Finset.sum_add_distrib]; abel
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg, mul_smul,
      RingHom.id_apply, ← Finset.smul_sum, smul_add]

/-- Aggregate horizontal price. -/
def widthPrice : (S.Panel → ℝ) →ₗ[ℝ] EPicR (S.gd 1) where
  toFun w := ∑ i, S.slotPrice i (fun j => w ⟨i,j⟩)
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (S.slotPrice i).map_add _ _)
  map_smul' _ _ := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => (S.slotPrice i).map_smul _ _)

def widthPart (j : S.Panel) : EPicR (S.gd 1) :=
  match j with
  | ⟨i,.inl t⟩ => -EPicR.cls (S.panelLine ⟨i,.inl t⟩)
  | ⟨i,.inr j⟩ => S.auxClass i j

lemma slotPrice_eq (w : (S.profile i).Panel → ℝ) :
    S.slotPrice i w = ∑ j, w j • S.widthPart ⟨i,j⟩ := by
  rw [Fintype.sum_sum_type]
  simp only [widthPart,smul_neg,← neg_smul]
  rfl

lemma widthPrice_eq (w : S.Panel → ℝ) :
    S.widthPrice w = ∑ j, w j • S.widthPart j := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun i _ => S.slotPrice_eq i _)

abbrev SlotWidth (w : (S.profile i).Panel → ℝ) : Prop :=
  InBand R.p w

def ValidWidth (w : S.Panel → ℝ) : Prop :=
  ∀ i, S.SlotWidth i (fun j => w ⟨i,j⟩)

lemma slotPrice_weight {w} (h : S.SlotWidth i w) :
    ∃ c : (S.profile i).Vertex → ℝ, (∀ v, 0 < c v) ∧
      S.slotPrice i w =
        (∑ v, c v • S.vertexClass i v) + ∑ j, w (.inr j) • S.auxClass i j := by
  obtain ⟨c,hc,e⟩ := pricePath_weights R.p (Fact.out : R.p.Prime).one_lt
    (w ∘ Sum.inl) h.mono h.ratio (fun t => EPicR.cls (S.panelLine ⟨i,.inl t⟩))
  exact ⟨c,hc,congrArg (· + _) e.symm⟩

lemma widthPrice_weight {w} (h : S.ValidWidth w) :
    ∃ c : S.Vertex → ℝ, (∀ v, 0 < c v) ∧
      S.widthPrice w =
        (∑ v, c v • S.vertexClass v.1 v.2) +
        ∑ j : S.Aux, w ⟨j.1,.inr j.2⟩ • S.auxClass j.1 j.2 := by
  choose c hc e using fun i => S.slotPrice_weight i (h i)
  refine ⟨fun v => c v.1 v.2, fun v => hc v.1 v.2, ?_⟩
  rw [Fintype.sum_sigma,Fintype.sum_sigma, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => e i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
