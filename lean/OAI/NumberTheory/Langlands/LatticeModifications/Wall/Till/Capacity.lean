module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gain
import Mathlib.Tactic.Module

/-!
# Missing mass and capacity

Paper 4. The row mass of an admissible price need not be conserved
when restricting to good labels. Instead, control the mass seen by a
"bad" well (labeled) via the small energy of that well.

First barrier: work at an ample horizon obtained from the well horizon
by an access price. At fixed resolution the whole well has a charge gap
(positive support prices bounded from zero on charged rows). Therefore
the *labeled* well's supported mass is controlled via a clipped variant
of that well at the original horizon.

Second barrier transfers the control to mass for other prices even at
much smaller scales. No gap assumed there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till
open AG Farm Filter

variable {Z : Type*} {R : Roster} {S : Shape R} (D : Till S Z)

def line (L : D.Horizon) (f : Z → ℝ) (i : D.Stage) : D.H i :=
  L i - D.fc i f

def Weak (L : D.Horizon) : Prop :=
  ∀ᶠ i in D.filter, L i ∈ (D.farm i).special.gd.weak

variable {D} {L M : D.Horizon} {f g : Z → ℝ}

lemma weak_zero : D.Weak 0 :=
  .of_forall fun _ => zero_mem _

lemma Weak.add (a : D.Weak L) (b : D.Weak M) : D.Weak (L + M) :=
  (a.and b).mono fun _ ⟨x,y⟩ => add_mem x y

lemma Weak.smul (a : D.Weak L) {t : ℝ} (ht : 0 ≤ t) : D.Weak (t • L) :=
  a.mono fun _ x => PointedCone.smul_mem _ ht x

lemma Weak.gold (a : D.Weak L) : D.Gold L 0 :=
  gold_of paid_zero (a.mono fun i x => by rw [map_zero,sub_zero]; exact x)

lemma Valid.enlarge {A} (hf : D.Valid L f A) (a : D.Weak (M-L)) : D.Valid M f A := by
  have k := (a.gold.mono (Set.subset_univ A)).add hf
  rwa [sub_add_cancel,zero_add] at k

variable {i : D.Stage} {c : (D.farm i).Crop}

lemma total (hc : c.Honest) (L : D.Horizon) (f) :
    ∑ r, c.load (D.line L f i) r = c.gross (L i) := by
  change c.gross (D.line L f i) = _
  simpa only [line,fc_def,map_neg,← sub_eq_add_neg] using hc.gross_add_cl (L i) (-(D.fee i f))

variable (D) in
def posRows (f : Z → ℝ) (i : D.Stage) (c : (D.farm i).Crop) : Finset c.ι :=
  Finset.univ.filter fun r => 0 < f (D.look i (c.row r))

variable (D) in
def posCharge (L : D.Horizon) (f : Z → ℝ) (i : D.Stage) (c : (D.farm i).Crop) : ℝ :=
  ∑ r ∈ D.posRows f i c, c.load (D.line L f i) r

lemma Valid.row_dom (hf : D.Gold L f) (h : D.Good) (rg : D.Paid g) (le : f ≤ g)
    {B : D.Horizon} (bw : D.Weak B)
    {t : ℝ} (ht : 0 ≤ t) (dom : D.Weak (D.line L g - t • B)) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop), c.Detailed → ∀ r,
      f (D.look i (c.row r)) = g (D.look i (c.row r)) →
      t^c.dim * c.load (B i) r ≤ c.load (D.line L f i) r := by
  filter_upwards [h.fine,hf.global h,hf.paid.ev,rg.ev,bw,dom] with i fi wk rf rpg w delta c hc r e
  refine hc.loadLower (mild_of_weak w _) ht (mild_of_weak wk _) fun x ex => ?_
  have k := add_mem (GD.mem_weak_iff.mp delta x) (conform h fi rf rpg le _ x ex e)
  have eq : D.line L f i - t • B i =
      (D.line L g - t • B) i + (D.fc i g - D.fc i f) := by
    rw [Pi.sub_apply,Pi.smul_apply,line,line]; abel
  rw [eq]; exact k

/-- Admission comparison principle on the rows with the upper price
positive, using that both prices then agree on the complement. -/
lemma Valid.cover (hf : D.Gold L f) (h : D.Good) (hg : D.Gold L g) (le : f ≤ g) (lo : 0 ≤ f) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop), c.Detailed →
      ∑ r ∈ D.posRows g i c, c.load (D.line L f i) r ≤ D.posCharge L g i c := by
  classical
  have row := hf.row_dom h hg.paid le (B := D.line L g) (hg.global h) zero_le_one
    (by rw [one_smul,sub_self]; exact weak_zero)
  filter_upwards [row] with i k c hc
  let sub := Finset.subset_univ (D.posRows g i c)
  rw [posCharge]
  have e := (total hc.toHonest L f).trans (total hc.toHonest L g).symm
  rw [← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub (f := c.load (D.line L g i))] at e
  suffices ∑ r ∈ Finset.univ \ D.posRows g i c, c.load (D.line L g i) r ≤
      ∑ r ∈ Finset.univ \ D.posRows g i c, c.load (D.line L f i) r from by linarith only [e, this]
  refine Finset.sum_le_sum fun r hr => ?_
  have not := (Finset.mem_sdiff.mp hr).2
  have eq : f (D.look i (c.row r)) = g (D.look i (c.row r)) :=
    le_antisymm (le _) ((not_lt.mp (fun p => not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩))).trans
      (lo _))
  simpa only [one_pow,one_mul] using k c hc r eq

variable (D) in
/-- Energy in parameter units, not physical units. -/
def cost (L : D.Horizon) (f : Z → ℝ) (i : D.Stage) (c : (D.farm i).Crop) :=
  c.delta 1 (L i) 0 (D.fee i f)

lemma Valid.cost_mono (hf : D.Gold L f) (h : D.Good) (hg : D.Gold L g) (le : f ≤ g) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop), c.Honest →
      D.cost L f i c ≤ D.cost L g i c := by
  filter_upwards [hf.global h,hg.global h, hf.paid.fee h,hg.paid.fee h] with i a b rf rg c hc
  rw [cost,cost,← hc.delta_trans 1 (L i) 0 (D.fee i f) (D.fee i g)]
  refine le_add_of_nonneg_right (hc.delta_nn a b fun r => ?_)
  rw [one_mul,map_sub,rg.2 (c.row r),rf.2 (c.row r)]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le _) h.money_pos.le)

lemma Valid.large (hf : D.Gold L f) (h : D.Good) (a : D.Weak L) (lo : 0 ≤ f) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop), c.Honest →
      ∀ (s : Finset c.ι) {b : ℝ}, (∀ r ∈ s, b ≤ f (D.look i (c.row r))) →
      (D.money * b) * ∑ r ∈ s, c.load (D.line L f i) r ≤
        D.cost L f i c * (c.dim + 1 : ℝ) := by
  filter_upwards [hf.global h,hf.paid.fee h,a] with i fwd ff w c hc s b sb
  refine hc.delta_right (d := 0) (t := 1) (L := L i) (by rwa [map_zero,sub_zero]) fwd ?_ s ?_
  · intro r
    rw [one_mul,sub_zero,ff.2 (c.row r)]
    exact mul_nonneg h.money_pos.le (lo _)
  intro r hr
  rw [one_mul,sub_zero,ff.2 (c.row r)]
  exact mul_le_mul_of_nonneg_left (sb r hr) h.money_pos.le

lemma Paid.off (rf : D.Paid f) (h : D.Good) (rg : D.Paid g)
    (flo : 0 ≤ f) (glo : 0 ≤ g) (apart : ∀ z, 0 < f z → g z = 0) :
    ∀ᶠ i in D.filter, ∀ y : D.Arc i, 0 < f (D.look i y) →
      Mild y (D.fc i g) ∧ Mild y (-(D.fc i g)) := by
  filter_upwards [h.fine,rf.ev,rg.ev] with i fi a b
  have ef := a.eff fi h.money_pos.le fun _ => flo _
  have eg := b.eff fi h.money_pos.le fun _ => glo _
  have dis : ∀ x, Space.ptMap (D.farm i).spIncl x ∈ VDivR.supp (D.fee i f) →
      Space.ptMap (D.farm i).spIncl x ∉ VDivR.supp (D.fee i g) := by
    intro x
    obtain ⟨z,e⟩ := fi.seen x
    rw [← e,a.support_iff h fi ef,b.support_iff h fi eg]
    intro lt
    rw [apart _ lt]; exact lt_irrefl _
  intro y hy
  have pos : y.center ∈ VDivR.supp (D.fee i f) := (a.support_iff h fi ef y).mpr hy
  have cl := ef.closed fi.good.toRegular
  exact ⟨fun x e => fi.shelter eg x (dis _ (e.mem_closed cl pos)),
    fun x e => fi.shade eg ef dis x (e.mem_closed cl pos)⟩

variable (D) in
def Floor (L : D.Horizon) (f : Z → ℝ) (δ : ℝ) (i : D.Stage) (c : (D.farm i).Crop) : Prop :=
  ∀ r, c.load (D.line L f i) r ≠ 0 → 0 < f (D.look i (c.row r)) → δ ≤ f (D.look i (c.row r))

/-- The charge floor transfers to every labeled part. -/
lemma Paid.floor (rf : D.Paid f) (h : D.Good) (rg : D.Paid g)
    (flo : 0 ≤ f) (le : f ≤ g) (part : ∀ z, 0 < f z → g z = f z) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop), c.Honest →
      ∀ (L) (δ : ℝ), D.Floor L g δ i c → D.Floor L f δ i c := by
  have off := rf.off h (rg.sub rf) flo (sub_nonneg.mpr le)
    (fun z p => sub_eq_zero.mpr (part z p))
  filter_upwards [off] with i k c hc L δ floor0 r ne pos
  rw [← part _ pos]
  refine floor0 r ?_ (by rwa [part _ pos])
  have e : c.load (D.line L f i) r = c.load (D.line L g i) r := by
    have k' := k _ pos
    have e : D.fc i (g-f) = D.line L f i - D.line L g i := by
      rw [map_sub,line,line]; abel
    rw [e,neg_sub] at k'
    exact hc.load_congr k'.1 k'.2
  exact e ▸ ne

lemma Weak.line_add (hw : D.Weak L) (hw' : D.Weak (D.line M f)) :
    D.Weak (D.line (L+M) f) :=
  ((hw.add hw')).mono fun i h => by
    rwa [line, Pi.add_apply, add_sub_assoc]

/-- First barrier. f a part of a well, g a fixed access price. For
fixed upper bound on g, any sufficiently small t works for `small`. -/
lemma Valid.barrier (hf : D.Gold L f) (h : D.Good) (wk : D.Weak L) (flo : 0 ≤ f)
    (hg : D.Gold L g) (glo : ∀ z, 1 ≤ g z)
    {δ t : ℝ} (cash : Cash t) (ht : 0 ≤ t) (ht' : t + t ≤ 1)
    (small : ∀ z, δ ≤ f z → t * (g z + f z) ≤ f z) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop), c.Detailed →
      let M : D.Horizon := D.line L g + L
      D.Floor M f δ i c →
      (D.money * t) * (t^c.dim * D.posCharge M f i c) ≤
        D.cost L f i c * (c.dim + 1 : ℝ) := by
  let J := D.line L g + L
  let B := D.line J f
  have bw : D.Weak B := Weak.line_add (hg.global h) (hf.global h)
  let v := t • (g + f)
  let e := f ⊓ v
  have rem : D.Weak (D.line L v - t • B) := by
    have eq : D.line L v - t • B = (1 - (t+t)) • L := by
      funext i
      simp only [Pi.sub_apply,line, v,map_smul,map_add,B,J,Pi.add_apply,Pi.smul_apply]
      module
    rw [eq]
    exact wk.smul (sub_nonneg.mpr ht')
  have vw : D.Weak (D.line L v) := by
    have a := rem.add (bw.smul ht)
    rwa [sub_add_cancel] at a
  have vg : D.Gold L v := gold_of ((hg.paid.add hf.paid).smul cash) vw
  have eg : D.Gold L e := hf.inf vg h
  have vlo (z) : t ≤ v z := by
    change t ≤ t * (g z + f z)
    exact le_mul_of_one_le_right ht ((glo z).trans (le_add_of_nonneg_right (flo z)))
  have elo : 0 ≤ e := le_inf flo (fun z => ht.trans (vlo z))
  have rd := eg.row_dom h vg.paid inf_le_right bw ht rem
  filter_upwards [rd,eg.large h wk elo, eg.cost_mono h hf inf_le_left] with i row large mono c hc
  intro _ floor0
  change (D.money * t) * (t^c.dim * D.posCharge J f i c) ≤ _
  let s := (D.posRows f i c).filter (fun r => c.load (B i) r ≠ 0)
  have win (r) (hr : r ∈ s) : e (D.look i (c.row r)) = v (D.look i (c.row r)) :=
    min_eq_right (small _ (floor0 r (Finset.mem_filter.mp hr).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2))
  have eq : D.posCharge J f i c = ∑ r ∈ s, c.load (B i) r :=
    (Finset.sum_subset (Finset.filter_subset ..)
      (fun _ m n => of_not_not fun ne => n (Finset.mem_filter.mpr ⟨m,ne⟩))).symm
  rw [eq, Finset.mul_sum _ _ (t^c.dim)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mono c hc.toHonest) (by positivity))
  refine le_trans ?_ (large c hc.toHonest s (b := t) (fun r hr => (vlo _).trans_eq (win r hr).symm))
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r hr => row c hc r (win r hr)) (mul_nonneg h.money_pos.le ht)

/-- Second barrier. f well (positive charges restricted), g
test price (mass to be controlled on selected rows). -/
lemma Valid.catch (hf : D.Gold L f) (h : D.Good) (flo : 0 ≤ f)
    (hg : D.Gold M g) (glo : 0 ≤ g)
    {t : ℝ} (cash : Cash t) (ht : 0 ≤ t) (dom : D.Weak (L - t • M)) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop), c.Detailed →
      ∀ (s : Finset c.ι), (∀ r ∈ s, 0 < f (D.look i (c.row r)) ∧
        t * g (D.look i (c.row r)) ≤ f (D.look i (c.row r))) →
      t^c.dim * ∑ r ∈ s, c.load (D.line M g i) r ≤ D.posCharge L f i c := by
  have k := (hg.smul cash ht).enlarge dom
  have eg := hf.inf k h
  have lo : 0 ≤ f ⊓ t • g := le_inf flo (fun _ => mul_nonneg ht (glo _))
  have rem : D.Weak (D.line L (t • g) - t • D.line M g) := by
    have e : D.line L (t • g) - t • D.line M g = L - t • M := by
      funext i
      simp only [Pi.sub_apply,line,map_smul,Pi.smul_apply,smul_sub]
      abel
    rwa [e]
  have rd := eg.row_dom h k.paid inf_le_right (hg.global h) ht rem
  filter_upwards [rd,eg.cover h hf inf_le_left lo,eg.global h] with i row cover ew c hc s win
  rw [Finset.mul_sum]
  refine le_trans ?_ (cover c hc)
  have sub : s ⊆ D.posRows f i c :=
    fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(win r hr).1⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => hc.toHonest.load_nonneg (mild_of_weak ew _)))
  exact Finset.sum_le_sum fun r hr => row c hc r (min_eq_right (win r hr).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till
