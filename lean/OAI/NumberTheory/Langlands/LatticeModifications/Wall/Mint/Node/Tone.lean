module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Sample
public import OAI.NumberTheory.Langlands.AG.Expansion
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.EulerOn
import OAI.NumberTheory.Langlands.AG.EQC.Preadditive
import OAI.NumberTheory.Langlands.AG.PairOct

/-! # Reading weak K differencing under the charge -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG _root_.CategoryTheory Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

variable {X Y Z : Space k} {f : Y ⟶ X} {g : Z ⟶ Y}
variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma lead_add (hf : BRep f) {x a y b : Op f} {i}
    (h : x.Leads i a) (h' : y.Leads i b) : (x+y).Leads i (a+b) :=
  ⟨fun j l => by rw [Op.part_add hf,h.lower j l,h'.lower j l,add_zero],
    by rw [Op.part_add hf,h.part,h'.part]⟩

lemma lead_smul (hf : BRep f) {x a : Op f} {i} (h : x.Leads i a) (q : ℚ) :
    (q • x).Leads i (q • a) :=
  ⟨fun j l => by rw [Op.part_smul hf,h.lower j l,smul_zero],
    by rw [Op.part_smul hf,h.part]⟩


lemma lead_then (hf : BRep f) (hg : BRep g)
    {x a : Op f} {y b : Op g} {i j}
    (h : x.Leads i a) (h' : y.Leads j b) {l} (e : g ≫ f = l) :
    (x.thenAs y e).Leads (i+j) (a.thenAs b e) := by
  subst l
  exact h.thenOp h' hf hg

variable [ChowCharge k] [ChargeAPI k]

omit [GradeLaw (Space k)] [HomogeneousSeeds (Space k)] in
lemma charge_left {s} (hs : IsClosed s) (x : WK (X:=X) Set.univ) (y : WK s) :
    charge (incl s) s (WK.mul Set.inter_subset_right x y) =
      Op.scale (charge (𝟙 X) Set.univ x) (charge (incl s) s y) := by
  have aux {r t} (e : Set.univ ∩ s = r) (u : ptMap (𝟙 X) ⁻¹' s = t)
      (c : Carries (incl s) t) :
      charge (incl s) r (WK.mul e.subset x y) =
        Op.scale (charge (𝟙 X) Set.univ x) (charge (incl s) t (WK.pull (𝟙 X) u.subset y)) := by
    subst r t
    exact charge_mul (.id _) hs c (Category.comp_id _) x y
  rw [aux (Set.univ_inter _) (show _ = s by ext; simp) (.of_closed hs),WK.pull_id]


variable [Orientation k] [CycleAPI k] [FlatAPI k] [EulerAPI k] [ChernAPI k]
  [StampChargeAPI k]

lemma line_leads (L : ELine (GD.discrete X)) :
    (charge (𝟙 X) Set.univ (WK.forget (WK.LE L - 1))).Leads 1 (c1 L.val) := by
  let d : EStamp (GD.discrete X) := ⟨L,0⟩
  have er (x : WK (X:=X) Set.univ) : WK.enlarge Set.Subset.rfl x = x := by
    induction x using WK.inductionOn <;> simp [*]
  have h := (StampChargeAPI.leads d isClosed_univ (Set.subset_univ _)).post
    (proper isClosed_univ) (.id _) (Category.comp_id _)
  rw [eulerOn_top d.stamp.L.dual.isLine _ isClosed_univ (Set.subset_univ _),
    charge_post (.of_closed isClosed_univ) (.id _) _ _ Set.Subset.rfl, er, WK.koszE_univ] at h
  have e : c1 L.val = -c1 d.stamp.L.dual := by
    let u := QC.Line.one X
    have g : c1 (u.mul u) = c1 u := c1_iso (QC.tensorLid _)
    rw [c1_mul,add_eq_left] at g
    rw [eq_neg_iff_add_eq_zero,add_comm, ← c1_mul, ← g]
    exact c1_iso L.val.evalIso
  rw [e,← neg_sub (1 : WK _ _) (WK.LE L),map_neg,map_neg]
  simpa only [neg_one_smul] using! lead_smul (.id _) h (-1)


variable [WK.StackAPI k]

lemma delta_leads {X : Node k} {ι : Type} {L : ι → ELine X.gd}
    {T} {t : EO.Profile X.gd T} {s} {e : t.Cut X.cap s} {M}
    (m : Swatch L t M) {y n b}
    (h : (t.act e (EO.charge y)).Leads n b) (i : ι) :
    (t.act e (EO.charge (X.delta (L i) y))).Leads (1+n) (Op.scale (c1 (M i).val) b) := by
  have ew : t.wk t.univ (WK.LE (L i) - 1) = WK.forget (WK.LE (M i) - 1) := by
    apply congrArg WK.forget
    refine t.ewk_of_pull _ _ _ ?_
    change WK.pullG _ (Set.subset_univ _) _ = WK.pullG _ (Set.subset_univ _) _
    rw [map_sub,map_sub,WK.pull_LE,WK.pull_LE,WK.pullG_one,WK.pullG_one,WK.LE_iso _ _ (m i).some]
  have cl := e.closed X.closed
  rw [EO.act_charge X.closed] at h ⊢
  rw [delta,t.wk_mul _ t.univ e,ew,charge_left cl]
  exact lead_then (.id _) (proper cl).rep (line_leads (M i)) h (Category.comp_id _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

