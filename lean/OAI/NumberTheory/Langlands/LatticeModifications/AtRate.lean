module

public import OAI.NumberTheory.Langlands.LatticeModifications.DiamondLipschitz
public import OAI.NumberTheory.Langlands.LatticeModifications.Facet

/-!
# Width and slope control
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  {X Y : C}

def rate (x : Sb X) : ℝ := (len C).profile x.obj 0

lemma rate_nonneg (x : Sb X) : 0 ≤ rate x := (len C).profile_nonneg ..

lemma rate_le {x y : Sb X} (h : x ≤ y) : rate x ≤ rate y :=
  (len C).profile_monic (Sb.ofLE_monic h) _

lemma rate_sup (x y : Sb X) : rate (x ⊔ y) ≤ rate x + rate y := by
  simpa only [rate, Length.profile_bip, bip.range_desc, Sb.range_incl]
    using (len C).profile_epic (bip.desc x.incl y.incl).factor_epic 0

lemma rate_push (f : Mor X Y) (x : Sb X) : rate (f.push x) ≤ rate x := by
  simpa only [rate, Mor.range_seq, Sb.range_incl]
    using (len C).profile_epic (x.incl ≫ₐ f).factor_epic 0

@[simp] lemma rate_bot : rate (⊥ : Sb X) = 0 :=
  (len C).profile_killed (killed_cut_iff.mpr bot_le)

structure AtRate (h r : ℝ) (x : Sb X) : Prop where
  killed : Killed h x.obj
  le : rate x ≤ r

namespace AtRate

open CategoryTheory.Langlands

variable {h r s : ℝ} {x x' : Sb X}

lemma nonneg (hx : AtRate h r x) : 0 ≤ r :=
  (rate_nonneg _).trans hx.le

omit [LocalCore C] in
lemma mono (hx : AtRate h r x) {h' : ℝ} (hh : h ≤ h') (hrs : r ≤ s) :
    AtRate h' s x :=
  ⟨hx.killed.mono hh, hx.le.trans hrs⟩

lemma sub (hx : AtRate h r x) (hx' : x' ≤ x) :
    AtRate h r x' :=
  ⟨killed_cut_mono hx.killed hx', (rate_le hx').trans hx.le⟩

lemma bot : AtRate h 0 (⊥ : Sb X) :=
  ⟨killed_cut_iff.mpr bot_le, rate_bot.le⟩

lemma sup (hx : AtRate h r x) (hx' : AtRate h s x') :
    AtRate h (r + s) (x ⊔ x') :=
  ⟨killed_cut_sup hx.killed hx'.killed, (rate_sup ..).trans (add_le_add hx.le hx'.le)⟩

lemma push (hx : AtRate h r x) (f : Mor X Y) :
    AtRate h r (f.push x) :=
  ⟨killed_cut_push hx.killed _, (rate_push ..).trans hx.le⟩

lemma bound (hx : AtRate h r x) : rk x ≤ max h 0 * r :=
  le_trans ((len C).h_killed hx.killed).symm.le
    (((len C).profile_zero_le_iff ..).mp hx.le h)

lemma sum {ι : Type*} (I : Finset ι) (x : ι → Sb X) (r : ι → ℝ)
    (hx : ∀ i ∈ I, AtRate h (r i) (x i)) :
    AtRate h (∑ i ∈ I, r i) (I.sup x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.sup_empty] using bot
  | insert a i ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (hx a (Finset.mem_insert_self ..)).sup (ih fun _ hk => hx _ (Finset.mem_insert_of_mem hk))

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  [Subsingleton (Eval C)]

lemma diamond {y : Sb Y} (hx : AtRate h r x) (hy : AtRate h s y) :
    AtRate h (r*s) (diamond h x y) := by
  constructor
  · exact killed_diamond hx.killed y
  · refine le_trans ?_ (mul_le_mul hx.le hy.le (rate_nonneg _) hx.nonneg)
    unfold rate _root_.OAI.NumberTheory.Langlands.LatticeModifications.diamond
    rw [← ProfileTensor.profile_tensor]
    exact (len C).profile_epic (Mor.factor_epic _) 0

lemma facet {W : ℝ} (hw : 0 ≤ W) {A B : FB C} {x : Sb (win W A)} {y : Sb (win W B)}
    (hx : AtRate h r x) (hy : AtRate h s y) :
    AtRate h (r*s) (facet h x y) := by
  obtain ⟨g,e,-⟩ := facet_iso hw A B
  have a := (hx.diamond hy).push g
  rwa [← push_facet hw, ← Mor.seq_push, e, Mor.aid_push] at a

end AtRate

end OAI.NumberTheory.Langlands.LatticeModifications
