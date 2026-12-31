module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KTest
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CostGap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Peeling: KS gives detectors and generation

At the last layer of a Koszul cube with zero floor, the gap controls
the generation defect by projection. At the zeroth layer, joint detection
uses two exactness costs: the subcube gap at layer one and the full cube
gap at layer zero. Indeed a vector paying along every axis gives a tuple
in demand at layer one by differential squared zero. The gap accounts
for whether that tuple is already a boundary with source in our cut;
the second gap controls the full kernel of the differential on layer zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Peel

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT
open Cube

section

variable {C : Ac} [Abel C] (L : Length C ℝ)

section Defect
variable {X Y : C} {A B A' B' : Sb X}

lemma defect_inf (A B : Sb X) : L (A.defect B) = L.sb A - L.sb (A ⊓ B) := by
  have h := L.sb_push_add B.proj A
  rw [Sb.ker_proj] at h
  exact eq_sub_of_add_eq h

lemma defect_sup (A B : Sb X) : L (A.defect B) = L.sb (A ⊔ B) - L.sb B := by
  rw [defect_inf]
  linarith [L.modular A B]

lemma mono (h : A ≤ A') (k : B' ≤ B) : L (A.defect B) ≤ L (A'.defect B') := by
  apply le_trans (b := L (A'.defect B))
  · rw [defect_sup, defect_sup]
    exact sub_le_sub (L.sb_mono (sup_le_sup h le_rfl)) le_rfl
  · rw [defect_inf, defect_inf]
    exact sub_le_sub le_rfl (L.sb_mono (inf_le_inf_left _ k))

lemma push (f : Mor X Y) (A B : Sb X) :
    L ((f.push A).defect (f.push B)) ≤ L (A.defect B) := by
  rw [defect_sup, defect_sup, ← Mor.push_sup]
  have h : L.sb (B ⊓ f.ker) ≤ L.sb ((A ⊔ B) ⊓ f.ker) :=
    L.sb_mono (inf_le_inf_right _ le_sup_right)
  linarith [L.sb_push_add f (A ⊔ B), L.sb_push_add f B]

lemma project (f : Mor X Y) {A' B' : Sb Y} (ha : A' ≤ f.push A) (hb : f.push B ≤ B') :
    L (A'.defect B') ≤ L (A.defect B) :=
  (mono L ha hb).trans (push L f A B)

lemma reflect (f : Mor X Y) (A B : Sb X) :
    L (A.defect B) ≤ L ((f.push A).defect (f.push B)) + L.sb f.ker := by
  rw [defect_sup, defect_sup, ← Mor.push_sup]
  have h : L.sb ((A ⊔ B) ⊓ f.ker) ≤ L.sb f.ker := L.sb_mono inf_le_right
  linarith [L.sb_push_add f (A ⊔ B), L.sb_push_le f B]

end Defect

variable {n : ℕ} {X : Vtx n → C}
  (e : ∀ s t, Edge s t → Mor (X s) (X t)) (P : ∀ s, Sb (X s))

local notation "zeroCuts" => (fun _ => ⊥)

private lemma layer_bot (k : ℕ) : layerCut X zeroCuts k = ⊥ := Sb.prodPi_bot _

lemma ker_zero :
    L (gap X e (fun _ => ⊤) zeroCuts 0) = L.sb (diff X e 0).ker := by
  simp [gap, demand, supply, layerCut, defect_inf]

private lemma entry_push (k) (s : Layer n k) (t : Layer n (k+1)) (A : Sb (X s))
    (B : Sb (X t)) (h : ∀ g, (e s t g).push A ≤ B) :
    (bipro.entry (diff X e k) t s).push A ≤ B := by
  rw [entry_diff]
  by_cases g : Edge s.val t.val
  · rw [inc_edge g]
    have sg : sign s.val t.val ^ 2 = 1 := by rw [pow_two, g.sign_sq]
    rcases sq_eq_one_iff.mp sg with h' | h'
    · rw [h', one_smul]
      exact h g
    rw [h', neg_smul, one_smul, Mor.neg_push]
    exact h g
  · simp [inc_zero g]

lemma detect (sq : diff X e 0 ≫ₐ diff X e 1 = 0) (s : Layer n 0)
    (A : Sb (X s)) (h : ∀ (t : Layer n 1) g, (e s t g).push A ≤ P t.val) :
    L (A.defect (P s)) ≤
      L (gap X e P zeroCuts 1) + L (gap X e (fun _ => ⊤) zeroCuts 0) := by
  rw [ker_zero]
  apply le_trans (b := L (((bipro.incl (fun v : Layer n 0 => X v) s).push A).defect
    (layerCut X P 0)))
  · apply project L (bipro.proj _ s)
    · rw [← Mor.seq_push, bipro.incl_proj, Mor.aid_push]
    exact (Sb.le_prodPi_iff.mp le_rfl) s
  refine (reflect L (diff X e 0) _ _).trans (add_le_add ?_ le_rfl)
  rw [gap, supply, layer_bot, bot_sup_eq]
  refine mono L (le_inf (Sb.le_prodPi_iff.mpr ?_) ?_) le_rfl
  · intro t
    rw [← Mor.seq_push, ← Mor.seq_push]
    exact entry_push e 0 s t _ _ (h t)
  rw [← Mor.push_le_iff, ← Mor.seq_push, sq, Mor.zero_push]
  exact bot_le

lemma cover (k) (hk : k + 1 = n) (t : Layer n (k+1))
    (B : Sb (X t)) (h : ∀ (s : Layer n k) g, (e s t g).push (P s) ≤ B) :
    L ((P t).defect B) ≤ L (gap X e P zeroCuts (k+1)) := by
  have z : diff X e (k+1) = 0 := by
    apply bipro.ext_in
    rintro ⟨v, hv⟩
    have := level_add_codim v
    omega
  rw [gap, demand, z, Mor.zero_pull, inf_top_eq, supply, layer_bot, bot_sup_eq]
  apply project L (bipro.proj _ t)
  · have le : (bipro.incl _ t).push (P t) ≤ layerCut X P (k+1) :=
      Mor.push_le_iff.mpr (Sb.prodPi_le_iff.mp (le_refl (layerCut X P (k+1))) t)
    simpa only [← Mor.seq_push, bipro.incl_proj, Mor.aid_push] using (bipro.proj _ t).push_mono le
  · rw [← Mor.seq_push, Mor.push_le_iff, layerCut, Sb.prodPi_le_iff]
    intro s
    rw [← Mor.seq_pull, ← Mor.push_le_iff]
    exact entry_push e k s t _ _ (h s)

end

variable {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}
variable {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
  {f : ∀ j, StepOp (Y j) E} {x : Qty}

def SpokesSquared (p : Lamps M) (s : Station I) (f : ∀ j, StepOp (Y j) E) :=
  ∀ {x A m}, OrdMark s x A m → Fits s A m (full Y) →
    ∀ᶠ i in s.U.f,
      let e := spoke p f i (fun v => A i ∪ fill Y v i)
      diff _ e 0 ≫ₐ diff _ e 1 = 0

private lemma first_vertex (n) : level (⊥ : Vtx n) = 0 := by simp [level]
private lemma last_vertex (n) : level (⊤ : Vtx n) = n := by simp [level]

private lemma unfilled (i) : fill Y ⊥ i = ∅ := by simp [fill]
private lemma filled (i) : fill Y ⊤ i = full Y i := by simp [fill, full]

private lemma single {v : Vtx n} {j} (h : Step ⊥ v j) (i) : fill Y v i = Y j i := by
  have u : Finset.univ.filter (fun k => v k = true) = {j} := by
    ext k
    by_cases e : k = j
    · simp [e, h.tgt]
    · simp [e, ← h.same k e]
  rw [fill, u]
  simp

private lemma missing {v : Vtx n} {j} (h : Step v ⊤ j) (i) :
    fill Y v i = partialAt Y j i := by
  have u : Finset.univ.filter (fun k => v k = true) = Finset.univ.erase j := by
    ext k
    by_cases e : k = j
    · simp [e, h.src]
    · simp [e, h.same k e]
  rw [fill, u]
  rfl

private lemma wbot (i A E) : (⊥ : Plate p).wr i A E = ⊥ := Lamp.wrBot _
private lemma wtop (i A E) : (⊤ : Plate p).wr i A E = ⊤ := Lamp.wrTop _

lemma joint (bal : ∀ i, (p i).Balanced) (sq : SpokesSquared p s f)
    (total : OrdKS s x (fun _ => (⊤ : Plate p)) (fun _ => ⊥) f)
    {P : Plate p} (ks : OrdKS s x (fun _ => P) (fun _ => ⊥) f) :
    JointPull s x P P f := by
  intro A m w a
  have h0 := total A m w a 0
  have h1 := ks A m w a 1
  unfold PIT.Small at h0 h1
  unfold Ble PIT.Small
  have h := h1.add h0
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with i
    rw [(bal i).value]
    exact div_nonneg ((len _).nonneg _) (s.unit_pos ..).le
  filter_upwards [sq w a] with i sqi
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (s.unit_pos ..).le
  simp only [(bal i).value, tooth, wbot, wtop]
  let D v := A i ∪ fill Y v i
  have first : D ⊥ = A i := by unfold D; rw [unfilled, Finset.union_empty]
  have det := detect (len _) (spoke p f i D) (fun v => P.wr i (D v) (E i))
    sqi ⟨⊥, first_vertex n⟩ (Finset.univ.inf fun j =>
      (f j).pull P i (D ⊥) (A i ∪ Y j i))
  have det := det (by
    intro t e
    rw [Mor.push_le_iff]
    unfold spoke
    have ht : D t = A i ∪ Y e.step.choose i := congrArg (A i ∪ ·) (single e.step.choose_spec i)
    rw [ht]
    exact Finset.inf_le (Finset.mem_univ e.step.choose))
  rw [first] at det
  exact det

lemma zeroKS (bal : ∀ i, (p i).Balanced) :
    OrdKS s x (fun _ => (⊥ : Plate p)) (fun _ => ⊥) f := by
  intro A m _ _ k
  apply tendsto_const_nhds.congr
  intro i
  simp [(bal i).value, tooth, wbot, gap, defect_inf, demand, layerCut]

lemma generate {P : ℕ → Plate p} (k : ℕ) (hk : k+1 = n)
    (bal : ∀ i, (p i).Balanced)
    (ks : OrdKS s x (fun v => P (level v)) (fun _ => ⊥) f) :
    Generate s x (P k) (P (k+1)) f := by
  intro A m w a
  unfold Ble PIT.Small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ks A m w a (k+1)) ?_ ?_
  · filter_upwards with i
    rw [(bal i).value]
    exact div_nonneg ((len _).nonneg _) (s.unit_pos ..).le
  filter_upwards with i
  apply div_le_div_of_nonneg_right _ (s.unit_pos ..).le
  simp only [(bal i).value, tooth, wbot]
  let D v := A i ∪ fill Y v i
  have last : D ⊤ = A i ∪ full Y i := by unfold D; rw [filled]
  have det := cover (len _) (spoke p f i D) (fun v => (P (level v)).wr i (D v) (E i))
    k hk ⟨⊤, (last_vertex n).trans hk.symm⟩ (Finset.univ.sup fun j =>
      (f j).push (P k) i (A i ∪ partialAt Y j i) (D ⊤))
  have det := det (by
    intro v e
    unfold spoke
    have hv : D v = A i ∪ partialAt Y e.step.choose i :=
      congrArg (A i ∪ ·) (missing e.step.choose_spec i)
    rw [v.property, hv]
    exact Finset.le_sup (f := fun j => (f j).push (P k) i
      (A i ∪ partialAt Y j i) (D ⊤)) (Finset.mem_univ e.step.choose))
  rw [last, (last_vertex n).trans hk.symm] at det
  exact det
