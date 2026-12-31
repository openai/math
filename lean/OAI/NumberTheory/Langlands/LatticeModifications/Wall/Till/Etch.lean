module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till

/-!
# Etched and gold prices

This file records the line-cone ingredient in generating a
tropical metric and certifying discounted reserve prices (Paper 4
saturation). `Gold` prices are admissible (weakly). `Valid`
asserts this only on a given zone. Etching gives more: even the
negative corrected class is weak on specializations.

Recall money is in units where value(parameter)=1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till
open AG Filter

variable {R : Roster} {S : Shape R} {Z : Type*} (D : Till S Z)

/-- Admissibility on given valuation zones. -/
structure Valid (L : D.Horizon) (f : Z → ℝ) (A : Set Z) : Prop where
  paid : D.Paid f
  weak : ∀ᶠ i in D.filter, ∀ y : D.Arc i, D.look i y ∈ A →
    ∀ x, Space.ptMap (D.farm i).spIncl x = y.center →
      L i - D.fc i f ∈ (D.farm i).special.gd.weakAt x

abbrev Gold (L : D.Horizon) (f : Z → ℝ) :=
  D.Valid L f Set.univ

/-- Liability, even with either sign, along all specializations. -/
structure Etch (L : D.Horizon) (f : Z → ℝ) (A : Set Z) : Prop where
  paid : D.Paid f
  mild : ∀ᶠ i in D.filter, ∀ y : D.Arc i, D.look i y ∈ A →
    Farm.Mild y (L i - D.fc i f) ∧ Farm.Mild y (-(L i - D.fc i f))

variable {D} {L M : D.Horizon} {f g : Z → ℝ} {A B : Set Z}

lemma Etch.valid (hf : D.Etch L f A) : D.Valid L f A :=
  ⟨hf.paid, hf.mild.mono fun _ h y hy x e =>
    (h y hy).1 x (e.symm ▸ specializes_refl _)⟩

lemma Valid.global (hf : D.Gold L f) (h : D.Good) :
    ∀ᶠ i in D.filter, L i - D.fc i f ∈ (D.farm i).special.gd.weak := by
  filter_upwards [hf.weak, h.fine] with i hi fine
  refine GD.mem_weak_iff.mpr fun x => ?_
  obtain ⟨y,e⟩ := fine.seen x
  exact hi y trivial x e.symm

lemma gold_of (hf : D.Paid f)
    (h : ∀ᶠ i in D.filter, L i - D.fc i f ∈ (D.farm i).special.gd.weak) :
    D.Gold L f :=
  ⟨hf, h.mono fun _ hi _ _ x _ => GD.mem_weak_iff.mp hi x⟩

lemma Valid.mono (hf : D.Valid L f A) (hs : B ⊆ A) : D.Valid L f B :=
  ⟨hf.paid, hf.weak.mono fun _ h y hy => h y (hs hy)⟩

lemma Valid.swap (hf : D.Valid L f A) (he : ∀ᶠ i in D.filter, L i = M i) : D.Valid M f A :=
  ⟨hf.paid, (hf.weak.and he).mono fun _ hi => hi.2 ▸ hi.1⟩

lemma Etch.mono (hf : D.Etch L f A) (hs : B ⊆ A) : D.Etch L f B :=
  ⟨hf.paid, hf.mild.mono fun _ h y hy => h y (hs hy)⟩

lemma Etch.swap (hf : D.Etch L f A) (he : ∀ᶠ i in D.filter, L i = M i) : D.Etch M f A :=
  ⟨hf.paid, (hf.mild.and he).mono fun _ hi => hi.2 ▸ hi.1⟩

lemma Good.etch_const (h : D.Good) {c : ℝ} (hc : Cash c) :
    D.Etch 0 (fun _ => c) A := by
  refine ⟨h.paid_const hc, ?_⟩
  filter_upwards [h.fine] with i fi y hy
  rw [Pi.zero_apply,fi.fc_const,sub_zero,neg_zero]
  constructor <;> exact fun x _ => zero_mem _

lemma etch_zero : D.Etch 0 0 A := by
  refine ⟨paid_zero, .of_forall fun i y hy => ?_⟩
  rw [Pi.zero_apply,map_zero,sub_zero,neg_zero]
  constructor <;> exact fun x _ => zero_mem _

lemma Good.valid_const (h : D.Good) {c : ℝ} (hc : Cash c) :
    D.Valid 0 (fun _ => c) A := (h.etch_const hc).valid

lemma valid_zero : D.Valid 0 0 A := etch_zero.valid

lemma Valid.add (hf : D.Valid L f A) (hg : D.Valid M g A) :
    D.Valid (L + M) (f + g) A := by
  refine ⟨hf.paid.add hg.paid, ?_⟩
  filter_upwards [hf.weak,hg.weak] with i a b y hy x e
  rw [Pi.add_apply,map_add,add_sub_add_comm]
  exact add_mem (a y hy x e) (b y hy x e)

lemma Etch.add (hf : D.Etch L f A) (hg : D.Etch M g A) :
    D.Etch (L + M) (f + g) A := by
  refine ⟨hf.paid.add hg.paid, ?_⟩
  filter_upwards [hf.mild,hg.mild] with i a b y hy
  rw [Pi.add_apply,map_add,add_sub_add_comm,neg_add]
  exact ⟨fun x e => add_mem ((a y hy).1 x e) ((b y hy).1 x e),
    fun x e => add_mem ((a y hy).2 x e) ((b y hy).2 x e)⟩

lemma Valid.smul (hf : D.Valid L f A) {c : ℝ} (hc : Cash c) (hn : 0 ≤ c) :
    D.Valid (c • L) (c • f) A := by
  refine ⟨hf.paid.smul hc, ?_⟩
  filter_upwards [hf.weak] with i a y hy x e
  rw [Pi.smul_apply,map_smul,← smul_sub]
  exact PointedCone.smul_mem _ hn (a y hy x e)

lemma Etch.smul (hf : D.Etch L f A) {c : ℝ} (hc : Cash c) (hn : 0 ≤ c) :
    D.Etch (c • L) (c • f) A := by
  refine ⟨hf.paid.smul hc, ?_⟩
  filter_upwards [hf.mild] with i a y hy
  rw [Pi.smul_apply,map_smul,← smul_sub,← smul_neg]
  exact ⟨fun x e => PointedCone.smul_mem _ hn ((a y hy).1 x e),
    fun x e => PointedCone.smul_mem _ hn ((a y hy).2 x e)⟩

variable {α : Type*} {s : Finset α} {v : α → Z → ℝ} {hs : s.Nonempty} {l : α → D.Horizon}

lemma valid_sum (h : ∀ a ∈ s, D.Valid (l a) (v a) A) :
    D.Valid (∑ a ∈ s, l a) (∑ a ∈ s, v a) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (valid_zero (D := D) (A := A))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma etch_sum (h : ∀ a ∈ s, D.Etch (l a) (v a) A) :
    D.Etch (∑ a ∈ s, l a) (∑ a ∈ s, v a) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (etch_zero (D := D) (A := A))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma gold_sum (h : ∀ a ∈ s, D.Gold (l a) (v a)) :
    D.Gold (∑ a ∈ s, l a) (∑ a ∈ s, v a) :=
  valid_sum h

variable {i : D.Stage}

lemma Resolved.support_iff (rf : D.Resolved i f)
    (h : D.Good) (hi : D.Fine i)
    (hf : VDivR.Eff (D.fee i f)) (y : D.Arc i) :
    y.center ∈ VDivR.supp (D.fee i f) ↔ 0 < f (D.look i y) := by
  rw [y.center_mem hi.good.toRegular hf,(rf.fee hi).2 y]
  exact mul_pos_iff_of_pos_left h.money_pos

lemma conform {i : D.Stage} (h : D.Good) (hi : D.Fine i)
    (rf : D.Resolved i f) (rg : D.Resolved i g) (le : f ≤ g)
    (y : D.Arc i) (x) (e : Space.ptMap (D.farm i).spIncl x = y.center)
    (eq : f (D.look i y) = g (D.look i y)) :
    D.fc i g - D.fc i f ∈ (D.farm i).special.gd.weakAt x := by
  have eff := (rg.sub rf).eff hi h.money_pos.le fun _ => sub_nonneg.mpr (le _)
  rw [← map_sub]
  refine hi.shelter eff _ ?_
  rw [e,(rg.sub rf).support_iff h hi eff y,Pi.sub_apply,eq,sub_self]
  exact lt_irrefl _

lemma Valid.lower (hg : D.Valid L g A)
    (h : D.Good) (rf : D.Paid f) (le : f ≤ g)
    (sub : B ⊆ A) (eq : Set.EqOn f g B) : D.Valid L f B := by
  refine ⟨rf, ?_⟩
  filter_upwards [hg.weak, h.fine, rf.ev, hg.paid.ev] with i wk hi r s y hy x e
  rw [← sub_add_sub_cancel _ (D.fc i g)]
  exact add_mem (wk y (sub hy) x e) (conform h hi r s le y x e (eq hy))

lemma Valid.union (ha : D.Valid L f A) (hb : D.Valid L f B) :
    D.Valid L f (A ∪ B) :=
  ⟨ha.paid,(ha.weak.and hb.weak).mono fun _ ⟨a,b⟩ y hy => hy.elim (a y) (b y)⟩

lemma Valid.inf_guarded (hf : D.Valid L f A) (hg : D.Valid L g B)
    (h : D.Good) (sub : ∀ z ∈ A, g z < f z → z ∈ B) :
    D.Valid L (f ⊓ g) A := by
  have r := h.clip hf.paid hg.paid
  refine ((hf.lower h r inf_le_left
    (B := {z | z ∈ A ∧ f z ≤ g z}) (fun _ hz => hz.1) (fun _ hz => min_eq_left hz.2)).union
    (hg.lower h r inf_le_right (B := {z | z ∈ B ∧ g z ≤ f z}) (fun _ hz => hz.1)
      (fun _ hz => min_eq_right hz.2))).mono ?_
  intro z hz
  exact (le_or_gt (f z) (g z)).elim (fun e => .inl ⟨hz,e⟩)
    (fun e => .inr ⟨sub z hz e, e.le⟩)

lemma Valid.inf (hf : D.Valid L f A) (hg : D.Valid L g A)
    (h : D.Good) : D.Valid L (f ⊓ g) A :=
  hf.inf_guarded hg h fun _ hz _ => hz

/-- Finite covering by prices paid and admissible on winning zones. -/
lemma gold_cover (h : D.Good)
    (rf : D.Paid f) (lower : ∀ a ∈ s, f ≤ v a)
    (branch : ∀ a ∈ s, D.Valid L (v a) {z | f z = v a z})
    (cover : ∀ z, ∃ a ∈ s, f z = v a z) :
    D.Gold L f := by
  refine ⟨rf,?_⟩
  have : ∀ a ∈ s, D.Valid L f {z | f z = v a z} :=
    fun a ha => (branch a ha).lower h rf (lower a ha) .rfl fun _ hz => hz
  have lower_all : ∀ᶠ i in D.filter, ∀ a ∈ s, ∀ y : D.Arc i,
      f (D.look i y) = v a (D.look i y) →
      ∀ x, Space.ptMap (D.farm i).spIncl x = y.center →
        L i - D.fc i f ∈ (D.farm i).special.gd.weakAt x := by
    exact (eventually_all_finset s).mpr fun a ha => (this a ha).weak
  refine lower_all.mono fun i hi y _ => ?_
  obtain ⟨a,ha,e⟩ := cover (D.look i y)
  exact hi a ha y e

lemma Good.gold_inf' (h : D.Good)
    (hs : s.Nonempty) (hv : ∀ a ∈ s, D.Gold L (v a)) :
    D.Gold L (s.inf' hs v) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [Finset.inf'_singleton]; exact hv _ (Finset.mem_singleton_self _)
  | @cons a s ha hs ih =>
    rw [Finset.inf'_cons hs]
    exact (hv _ (Finset.mem_cons_self ..)).inf (ih fun b hb => hv _ (Finset.mem_cons_of_mem hb)) h

/-- Switch on a clopen piece of the discount support using a detector.
Here f is the apex, g the discounted price, t the detector. -/
lemma Valid.select (hf : D.Valid L f A) (hg : D.Valid L g A)
    (h : D.Good) (le : g ≤ f)
    {t w : Z → ℝ} (rt : D.Paid t) (nt : 0 ≤ t)
    (room : ∀ z, 0 < t z → f z - g z ≤ t z)
    (exp : ∀ z, w z = if 0 < t z then g z else f z) :
    D.Valid L w A := by
  have low : g ≤ w := fun z => by
    rw [exp]; split; exact le_rfl; exact le z
  have hi : w ≤ f := fun z => by
    rw [exp]; split; exact le z; exact le_rfl
  have rp : D.Paid w := by
    have e : w = g ⊔ (f - t) := by
      funext z
      rw [exp,Pi.sup_apply,Pi.sub_apply]
      split
      · next hz => exact (max_eq_left (sub_le_comm.mp (room z hz))).symm
      · next hz =>
        rw [le_antisymm (not_lt.mp hz) (nt z), sub_zero, sup_eq_right.mpr (le z)]
    rw [e]
    exact hg.paid.sup (hf.paid.sub rt) h
  refine ⟨rp,?_⟩
  filter_upwards [hf.paid.ev, hg.paid.ev, hf.weak, hg.weak, h.fine, rt.ev, rp.ev]
    with i rf rg vf vg fi rt' rp' y hy x e
  by_cases hit : 0 < t (D.look i y)
  · rw [← sub_add_sub_cancel _ (D.fc i g)]
    refine add_mem (vg y hy x e) ?_
    have eff := (rp'.sub rg).eff fi h.money_pos.le fun _ => sub_nonneg.mpr (low _)
    rw [← neg_sub, ← map_sub]
    have gateEff := rt'.eff fi h.money_pos.le fun _ => nt _
    refine fi.shade eff gateEff ?_ _ (by rw [e]; exact (rt'.support_iff h fi gateEff y).mpr hit)
    intro x' hx
    obtain ⟨y',e'⟩ := fi.seen x'
    have hit' := (rt'.support_iff h fi gateEff y').mp (e'.symm ▸ hx)
    rw [← e',(rp'.sub rg).support_iff h fi eff y',Pi.sub_apply,exp,ite_eq_left hit',sub_self]
    exact lt_irrefl _
  · rw [← sub_add_sub_cancel _ (D.fc i f)]
    exact add_mem (vf y hy x e) (conform h fi rp' rf hi y x e (by rw [exp,ite_eq_right hit]))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till
