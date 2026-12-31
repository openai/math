module

public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Via
public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Year
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# Book recipe through wardrobe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Dust
open scoped Ac

namespace TokensMS

theorem partialRecipe {K : Ac.{0}} [Tensor K] {S : Script} {E : Costumer K}
    {x : Costume E S} (e : E.On) (r : x.Ready) (v : x.View)
    {m : S.Record} (h : m.Sound) :
    PartialRecipe (x.year v) m (x.weave m) := by
  apply via h.names (r.valid m h) _ (e.mill h.names).heated rfl
  intro H sub
  exact (r.rank _).trans ((e.mill h.names).light H sub)


section Pull

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
  {f : AF N C} (p : Porthole f)

private theorem cylKer {x y : N} (m : Mor x y) (z : N) :
    p.cyl z (f.map m).ker = (f.map (m ▷ₐ z)).ker := by
  rw [← Mor.pull_bot, ← Mor.pull_bot]
  have bot : p.ten.cyl z (⊥ : Sb (f y)) = ⊥ := p.ten.cyl_bot _
  exact (p.ten.cyl_pre z m ⊥).trans (by rw [bot]; rfl)

private theorem cylPull (s : TFun K N) {x : K} {y : N}
    (m : Mor (s x) y) (z : K) :
    (p.pull s).cyl z (f.map m).ker =
      (f.map ((s.mul x z).inv ≫ₐ m ▷ₐ s z)).ker := by
  rw [Porthole.pull_cyl, cylKer, AF.map_seq, Mor.ker_seq]
  exact (f.iso (s.mul x z)).push_eq_pull _

variable {s : TFun K N} {M : Mill K Badge} (g : Chart M s)
  (W : WireSys K) (e : W.Emb (p.pull s).sys)
  (a : ∀ A, W.pred (M.b.v A)) {B : Badges}

private theorem emb_inf {x : K} {I : Type} (w : I → W.pred x)
    (S : Finset I) : e (S.inf w) = S.inf (fun i => e (w i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih => rw [Finset.inf_insert, e.app_inf, ih, Finset.inf_insert]

variable (hyp : ∀ A, A ⊆ B → (p.pull s).tag (f.map (g.π A)).ker = e (a A))
include hyp

private theorem take_row {I : Type} [Fintype I] (H) (A : I → Badges)
    (fit : ∀ i, A i ⊆ B) :
    (p.pull s).tag (f.map (g.termsπ H A)).ker ≤
      e (Finset.univ.inf fun i => W.pre (bipro.proj _ i)
        (W.ten.cyl _ (a (A i)))) := by
  rw [emb_inf]
  refine Finset.le_inf fun i _ => ?_
  rw [e.app_pre,e.app_cyl, ← hyp _ (fit i)]
  change (f.map _).ker ≤
      (f.map (s.map _)).pull ((p.pull s).cyl _ (f.map (g.π (A i))).ker)
  rw [cylPull]
  change (f.map _).ker ≤ (f.map (s.map _)).pull (f.map (g.termπ _ _)).ker
  rw [← Mor.ker_seq, ← AF.map_seq, ← Chart.termsπ_proj,AF.map_seq,Mor.ker_seq]
  exact Mor.push_le_iff.mp (by rw [Mor.push_ker]; exact bot_le)

private theorem mark_inj (c : Cell Badge) (fit : c.Fits B)
    (h : (p.pull s).tag (f.map (g.cob c)).ker =
      e (W.pre (M.cell c).d (Finset.univ.inf fun i =>
        W.pre (bipro.proj _ i) (W.ten.cyl _ (a (c.A ∪ i.j)))))) :
    (f.map (g.test c)).ker ≤ (f.map (g.cob c)).ker := by
  erw [Chart.test,AF.map_seq,Mor.ker_seq]
  rw [e.app_pre] at h
  exact le_trans (Mor.pull_mono _ (take_row p g W e a hyp _ _
    (fun i => Finset.union_subset fit.sub (Finset.mem_powerset.mp (fit.grains i.mates.mem))))) h.ge

theorem shine (q : g.Quotient B) (c : Cell Badge) (fit : c.Fits B)
    (h : (p.pull s).tag (f.map (g.cob c)).ker =
      e (W.pre (M.cell c).d (Finset.univ.inf fun i =>
        W.pre (bipro.proj _ i) (W.ten.cyl _ (a (c.A ∪ i.j))))))
    {X : C} (j : Mor X (f (g.mill.cell c).col))
    (z : j ≫ₐ f.map (g.mill.cell c).d = 0) :
    j ≫ₐ f.map (g.weave.retract c ≫ₐ g.weave.inc c) = j := by
  let k := j ≫ₐ f.map (g.col c).up
  have comp (Y : N) (m : Mor (g.mill.cell c).col Y) :
      k ≫ₐ f.map ((g.col c).down ≫ₐ m) = j ≫ₐ f.map m := by
    unfold k
    erw [Mor.seq_assoc, ← AF.map_seq, ← Mor.seq_assoc (g.col c).up, q.col fit.sub, Mor.aid_seq]
  have zt : k.range ≤ (f.map (g.test c)).ker := by
    rw [Mor.range_le_ker_iff,q.test fit,comp,z]
  have zc := Mor.range_le_ker_iff.mp (zt.trans (mark_inj p g W e a hyp c fit h))
  erw [Chart.cob,comp,AF.map_sub,AF.map_aid,Mor.seq_sub,Mor.seq_aid] at zc
  exact (sub_eq_zero.mp zc).symm

end Pull

end TokensMS

end OAI.NumberTheory.Langlands.LatticeModifications
