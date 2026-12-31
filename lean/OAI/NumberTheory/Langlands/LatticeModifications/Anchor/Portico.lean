module

public import OAI.NumberTheory.Langlands.LatticeModifications.Blot.Front

/-!
# Ports for pairs of point jobs

A port specifies one label origin and two plaque masks, the first and
second side. In an anchor receipt the two jobs use these footprints at
one common center. The condition `Inside Ω` means the labels can vary
independently on both sides and the relative offset still stays in
the interior, even with room to spare.

Partial order by shrinking **either** side or both, keeping label origin
fixed. `Over` for a family of ports over one port means it covers every
pair of parameters in the two masks (stronger than requiring the
families of masks cover on either side separately). This permits
mosaic subdivisions more general than product partitions.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Anchor

open MGL Set

variable {F : Type} [Field F] [NumberField F]

abbrev Plaque (S : FieldSetup F) := Jordan (Offset.Haar S.n F S.b)

@[ext]
structure Portico (S : FieldSetup F) where
  d : AutoSpace S.n F
  U : Plaque S
  V : Plaque S

namespace Portico

variable {S : FieldSetup F} (p : Portico S) (w : S.clock.Panel → ℝ)

abbrev left : Blot S := ⟨w,p.U,p.d⟩
abbrev right : Blot S := ⟨w,p.V,p.d⟩

def addr (u : Offset S.n F) : AutoSpace S.n F := (Offset.adel u)⁻¹ • p.d

@[simp] lemma addr_left : (p.left w).addr = p.addr := rfl
@[simp] lemma addr_right : (p.right w).addr = p.addr := rfl

lemma addr_mul (u g : Offset S.n F) :
    p.addr (u*g) = (Offset.adel g)⁻¹ • p.addr u := by
  simp [addr,mul_smul]

lemma addr_diff (u v : Offset S.n F) :
    (Offset.adel (u⁻¹*v))⁻¹ • p.addr u = p.addr v := by
  rw [← addr_mul, mul_inv_cancel_left]

instance : PartialOrder (Portico S) where
  le p q := p.d = q.d ∧ p.U ≤ q.U ∧ p.V ≤ q.V
  le_refl _ := ⟨rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩
  le_antisymm _ _ a b := Portico.ext a.1 (le_antisymm a.2.1 b.2.1) (le_antisymm a.2.2 b.2.2)

lemma le_def (q : Portico S) : p ≤ q ↔ p.d = q.d ∧ p.U ≤ q.U ∧ p.V ≤ q.V := Iff.rfl

def Inside (Ω : Set (Offset S.n F)) : Prop :=
  ∀ u ∈ closure (p.U : Set _), ∀ v ∈ closure (p.V : Set _), u⁻¹*v ∈ interior Ω

def Over {ι : Type*} (F : ι → Portico S) : Prop :=
  ∀ u ∈ p.U, ∀ v ∈ p.V, ∃ i, F i ≤ p ∧ u ∈ (F i).U ∧ v ∈ (F i).V

variable {p} {q : Portico S} {Ω Ω' : Set (Offset S.n F)}

lemma Inside.offset (h : p.Inside Ω) {u v} (hu : u ∈ p.U) (hv : v ∈ p.V) :
    u⁻¹*v ∈ Ω :=
  interior_subset (h u (subset_closure hu) v (subset_closure hv))

lemma Inside.sub (h : p.Inside Ω) (g : q ≤ p) : q.Inside Ω :=
  fun u hu v hv => h u (closure_mono g.2.1 hu) v (closure_mono g.2.2 hv)

lemma Inside.mono (h : p.Inside Ω) (g : Ω ⊆ Ω') : p.Inside Ω' :=
  fun u hu v hv => interior_mono g (h u hu v hv)

lemma Inside.rel {w} (h : p.Inside Ω)
    {a b} (ha : a ∈ (p.left w).trace) (hb : b ∈ (p.right w).trace) :
    ∃ g ∈ Ω, b = (Offset.adel g)⁻¹ • a := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨_,h.offset hu hv,(p.addr_diff u v).symm⟩

variable {ι κ : Type*} {s : ι → Portico S}

lemma Over.of_mem (i : ι) (h : s i = p) : p.Over s :=
  fun _ hu _ hv => ⟨i,by rw [h]; exact ⟨le_rfl,hu,hv⟩⟩

lemma Over.trans (h : p.Over s) {t : κ → Portico S} (g : ∀ i, (s i).Over t) : p.Over t := by
  intro u hu v hv
  obtain ⟨i,ip,iu,iv⟩ := h _ hu _ hv
  obtain ⟨k,ki,ku,kv⟩ := g i _ iu _ iv
  exact ⟨k,ki.trans ip,ku,kv⟩

lemma over_prod (p : Portico S) {U : ι → Plaque S} {V : κ → Plaque S}
    (hu : ∀ u ∈ p.U, ∃ i, U i ≤ p.U ∧ u ∈ U i)
    (hv : ∀ v ∈ p.V, ∃ j, V j ≤ p.V ∧ v ∈ V j) :
    p.Over (fun ij : ι × κ => ⟨p.d, U ij.1, V ij.2⟩) := by
  intro u hu' v hv'
  obtain ⟨i,iu,hi⟩ := hu u hu'
  obtain ⟨j,jv,hj⟩ := hv v hv'
  exact ⟨(i,j),⟨rfl,iu,jv⟩,hi,hj⟩

end Portico

/-- Prices/requested orders in slot order. -/
abbrev Fare := ℝ × ℝ

def Fare.Fits (q : Fare) (j : ℝ) : Prop :=
  0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < j

lemma Fare.Fits.mono {q : Fare} {j j'} (h : q.Fits j) (e : j ≤ j') : q.Fits j' :=
  ⟨h.1,h.2.1,h.2.2.trans_le e⟩

lemma Fare.Fits.left {q : Fare} {j} (h : q.Fits j) : q.1 ∈ Ioo 0 j :=
  ⟨h.1,(lt_add_of_pos_right _ h.2.1).trans h.2.2⟩

lemma Fare.Fits.right {q : Fare} {j} (h : q.Fits j) : q.2 ∈ Ioo 0 j :=
  ⟨h.2.1,(lt_add_of_pos_left _ h.1).trans h.2.2⟩

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
