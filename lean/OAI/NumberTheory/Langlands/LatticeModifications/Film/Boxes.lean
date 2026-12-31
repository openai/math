module

public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Film
open Lab

variable {ι : Type} {L : Lab ι}

lemma compact_box (y : ι → ℝ) (r : ℝ)
    {K W : Set (ι → ℂ)} (ck : IsCompact K) (i : K ⊆ L.tube) (cw : IsCompact W)
    {T : Set (ι → ℝ)} (ct : IsCompact T) :
    ∃ a m, 0 < a ∧ 1 ≤ m ∧ ∀ z ∈ K, ∀ x, x+z ∈ W →
      ∀ l, (∀ t ∈ l, t ∈ T) → Box L y r z x l m a := by
  have o : ∀ z ∈ im '' K, L.Pos z := by rintro _ ⟨z,h,rfl⟩; exact i h
  obtain ⟨b,p,g⟩ := compact_fits ((ct.image (continuous_const_smul r)).insert y)
    (ck.image continuous_im) o
  obtain ⟨m,_,j⟩ := compact_fitsC cw (ck.image continuous_im) o
  have u := inv_pos.mpr p
  refine ⟨b⁻¹, max m 1, u, le_max_right .., ?_⟩
  intro z hz x hx l hl
  have h := Set.mem_image_of_mem im hz
  have ok := (o _ h).nn
  refine ⟨u,zero_le_one.trans (le_max_right ..), ok, ?_, ?_, ?_⟩
  · simpa [inv_smul_smul₀ p.ne'] using
      ((g y (Set.mem_insert ..) _ h).le.smul u.le)
  · apply (j _ hx _ h).mono
    unfold Le
    rw [← sub_smul]
    exact ok.smul (sub_nonneg.mpr (le_max_left ..))
  · intro t ht
    rw [mul_smul]
    simpa [inv_smul_smul₀ p.ne'] using
      (g (r • t) (.inr ⟨_,hl t ht,rfl⟩) _ h).smul u.le

namespace Box
variable {r z x l m a} {y : ι → ℝ} (b : Box L y r z x l m a)
include b

lemma scale {s : ℝ} (p : 0 < s) :
    Box L y r (s • z) (s • x) l m (s*a) := by
  refine ⟨mul_pos p b.unit,b.aspect, ?_, ?_, ?_, ?_⟩
  · rw [mem_ctube,map_smul]
    exact NN.smul b.ok p.le
  · rw [map_smul,mul_smul]
    exact b.lower.smul p.le
  · rw [map_smul, ← smul_add, smul_comm m s]
    exact b.point.smul p.le
  · intro t ht
    rw [map_smul,mul_assoc,mul_smul]
    exact (b.asks t ht).smul p.le

lemma enlarge {n} (h : m ≤ n) : Box L y r z x l n a :=
  {b with
    aspect := b.aspect.trans h
    point := b.point.mono (by
      rw [Le,← sub_smul]
      exact NN.smul b.ok (sub_nonneg.mpr h)) }

lemma perturb {w u} (ok : w ∈ L.ctube) (h : L.FitsC (u+w) (m • im w)) :
    Box L y r (z+w) (x+u) l m a := by
  have k : L.Le (im z) (im (z+w)) := by
    rw [Le,map_add,add_sub_cancel_left]
    exact ok
  exact ⟨b.unit,b.aspect, add_mem_ctube b.ok ok,b.lower.trans k, by
    rw [map_add,smul_add,add_add_add_comm]
    exact b.point.add h, fun t ht => (b.asks t ht).mono k⟩

end Box


open Wall Wall.Ordnance

lemma box_iff {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {q : Counter S σ}
    {z x l r m a} :
    PriceBox q z x l r m a ↔ Box q.dir.cone (q.dir.old.vec 1) r z x l m a :=
  ⟨fun b => ⟨b.unit,b.aspect,b.ok,b.lower,b.point,b.asks⟩, fun b =>
    ⟨b.ok,b.unit,b.lower,b.aspect,b.point,b.asks⟩⟩

lemma scaled_cap (t : RateTag) (n dim : ℕ) (r m a y : ℝ) :
    rateCap t n dim r m (y*a) = rateCap t n dim r m a / y ^ (t.j+n) := by
  rw [rateCap,rateCap,mul_assoc,mul_pow]
  ring

end Film
end OAI.NumberTheory.Langlands.LatticeModifications
