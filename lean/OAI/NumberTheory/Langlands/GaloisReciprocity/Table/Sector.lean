module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Command
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Pair

/-!
# Pair sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections.Packet
variable {t : Terrain} {d : Desk t}

def sect (p : d.Pair) (s : Set t.good) : p.ambient.Single :=
  p.bridge (d.sector s Mat.one)

variable (p : d.Pair) (s u : Set t.good)

@[simp] lemma sect_empty : sect p ∅ = ⊥ := by
  unfold sect
  rw [← p.bridge.app_bot]
  congr 1
  funext i
  simp [Desk.sector]

@[simp] lemma sect_univ : sect p Set.univ = ⊤ := by
  unfold sect
  rw [← p.bridge.app_top]
  congr 1
  funext i
  simp [Desk.sector]

lemma sect_inter : sect p (s ∩ u) = sect p s ⊓ sect p u := by
  unfold sect
  rw [← p.bridge.app_inf]
  congr 1
  funext i
  change _ = _ ⊓ _
  by_cases h : i ∈ s <;> by_cases k : i ∈ u <;> simp [Desk.sector,h,k]

lemma sect_union : sect p (s ∪ u) = sect p s ⊔ sect p u := by
  unfold sect
  rw [← p.bridge.app_sup]
  congr 1
  funext i
  change _ = _ ⊔ _
  by_cases h : i ∈ s <;> by_cases k : i ∈ u <;> simp [Desk.sector,h,k]

def sector : Event p.ambient.Single :=
  ⟨sect p s, sect p sᶜ, disjoint_iff.mpr (by simp [← sect_inter]),
    codisjoint_iff.mpr (by simp [← sect_union])⟩

lemma center (x) : (sector p s).Splits x := p.central ..

lemma rk_sect_union (h : Disjoint s u) (x) :
    rk (x ⊓ sect p (s ∪ u)) = rk (x ⊓ sect p s) + rk (x ⊓ sect p u) := by
  have e := center p s (x ⊓ sect p (s ∪ u))
  have r : (s ∪ u) ∩ sᶜ = u := by
    rw [Set.union_inter_distrib_right, Set.inter_compl_self,Set.empty_union,
      Set.inter_eq_left.mpr (Set.subset_compl_iff_disjoint_right.mpr h.symm)]
  simp only [Event.Splits,sector,inf_assoc, ← sect_inter,r,
    Set.inter_eq_self_of_subset_right Set.subset_union_left] at e
  rw [← rk_sup_add_rk_inf,e,inf_inf_inf_comm,← sect_inter,
    Set.disjoint_iff_inter_eq_empty.mp h, sect_empty,inf_bot_eq, rk_bot,add_zero]

lemma rk_sectors {I : Type} [Fintype I] (c : t.good → I) (x) :
    ∑ i, rk (x ⊓ sect p {r | c r = i}) = rk x := by
  classical
  suffices f : ∀ s : Finset I, ∑ i ∈ s, rk (x ⊓ sect p {r | c r = i}) =
      rk (x ⊓ sect p {r | c r ∈ s}) by simpa using f Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih =>
    rw [Finset.sum_insert hn,ih, ← rk_sect_union]
    · simp only [Finset.mem_insert,Set.ofPred_or]
    · exact Set.disjoint_left.mpr fun r (e : c r = i) (h : c r ∈ s) => hn (e ▸ h)

variable {A : Zone t}

/-- High controlling low. -/
def highBout (h : ∀ i ∈ s, A i (-1)) : Bout d A where
  p := p.ambient
  ctrl := p.high
  tgt := p.low.comp d.sf
  hor := p.horizontal
  z := sector p s
  central := center p s
  rule _ e := p.switch_high s (fun i hi => e i _ (h i hi))

def lowBout (h : ∀ i ∈ s, A i 1) : Bout d A where
  p := p.ambient
  ctrl := p.low
  tgt := p.high.comp d.sf
  hor x := (p.horizontal x).symm
  z := sector p s
  central := center p s
  rule _ e := p.switch_low s (fun i hi => e i _ (h i hi))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
