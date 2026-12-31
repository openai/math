module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Domain
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-!
# A compact envelope of pigments

The gauge bounds give compactness without tracking or re-indexing face names.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open scoped Pointwise
open Set
variable {Leg : Type} {c : ClockData Leg}

namespace Domain

/-- One hue accounting for the width fee. -/
def Drop (D : Domain c) : Set (c.Pigment → ℝ) :=
  ⋃ d : Bool, (fun z : ℝ × c.Color => z.1 • c.ink d z.2) '' (Icc D.σ (1/D.σ) ×ˢ D.K)

/-- A positive and bounded number of drops. -/
def Envelope (D : Domain c) : Set (c.Pigment → ℝ) :=
  ⋃ n ∈ Set.Icc 1 ⌊1 / D.σ / D.σ⌋₊, n • D.Drop

variable {D : Domain c}

lemma Good.envelope (g : D.Good) : IsCompact D.Envelope := by
  have h : IsCompact D.Drop :=
    isCompact_iUnion fun d => (isCompact_Icc.prod g.compact).image
      (continuous_fst.smul ((c.continuous_ink d).comp continuous_snd))
  apply (finite_Icc ..).isCompact_biUnion
  intro n hn
  clear hn
  induction n with
  | zero => rw [zero_smul]; exact isCompact_singleton
  | succ n ih => rw [succ_nsmul]; exact ih.add h

lemma bold {p ord} (g : D.Good) (h : ∀ d, D.Strict p (ord d)) :
    ∀ y ∈ D.Envelope, c.Bold p ord y := by
  have k : ∀ y ∈ D.Drop, c.Bold p ord y := by
    rintro y hy
    obtain ⟨d,⟨x,t⟩,⟨hx,ht⟩,rfl⟩ := mem_iUnion.mp hy
    exact (.smul (.ink (h d t ht).1 (h d t ht).2) (g.pos.trans_le hx.1))
  intro y hy
  rw [Envelope,mem_iUnion₂] at hy
  obtain ⟨n,hn,hy⟩ := hy
  obtain hp := hn.1
  clear hn
  induction n,hp using Nat.le_induction generalizing y with
  | base => apply k; simpa using hy
  | succ n hn ih =>
    rw [succ_nsmul] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := hy
    exact .add (ih a ha) (k b hb)
end Domain

variable {D : Domain c} {I : Type*} [Fintype I] {cols : I → c.Color} {h : I → ℚ}

lemma Load.envelope [Nonempty I] (l : Load c D.σ cols h) (g : D.Good)
    (hc : ∀ i, cols i ∈ D.K) (side : I → Bool) :
    c.tint side cols (fun i => h i) ∈ D.Envelope := by
  have hb := (le_div_iff₀' g.pos).mpr l.total
  refine mem_iUnion₂.mpr ⟨Fintype.card I, ⟨Fintype.card_pos, Nat.le_floor ?_⟩, ?_⟩
  · rw [le_div_iff₀ g.pos]
    simpa using le_trans (Finset.sum_le_sum fun i _ => l.base i) hb
  rw [ClockData.tint_apply, ← Finset.card_univ]
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_smul,Finset.sum_empty]; exact rfl
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, succ_nsmul',Finset.sum_insert hi]
    apply add_mem_add _ ih
    have bi := le_trans (Finset.single_le_sum (fun j _ => g.pos.le.trans (l.base j))
      (Finset.mem_univ i)) hb
    exact mem_iUnion.mpr ⟨side i, (_, _), ⟨⟨l.base i,bi⟩,hc i⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
