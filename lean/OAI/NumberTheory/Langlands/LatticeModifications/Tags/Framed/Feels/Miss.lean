module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Vector
public import OAI.NumberTheory.Langlands.LatticeModifications.Contact.Colon

/-!
# Miss of a panel perturbation

How to measure a panel match by its reading. Short precision lemma.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

open Step Gauge

variable {n : ℕ} {E : Type} {P : Profile n E}
section
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {D : Tags P A R}
    {x : D.Framed} {i : P.Panel} {J : Ideal R} {y : D.String}
    {v : (P.step i).UpperIdx → A}

/-- Panel depth criterion. -/
lemma Feels.close_iff (h : x.Feels i J y v) :
    Coset.Close J (x.string.post i) (y.post i) ↔
      ∀ j, v j ∈ J.comap (algebraMap A R) ⊔ Ideal.span {D.tag i} := by
  rw [post_lead]
  unfold Feels at h
  constructor
  · intro c
    let K := J.comap (algebraMap A R) ⊔ Ideal.span {D.tag i}
    have ht : D.tag i ∈ K := (show _ ≤ K from le_sup_right) (Ideal.subset_span rfl)
    obtain ⟨e,r⟩ := exists_edge (g := (P.step i).upper v) (D.z_val i).symm (Congr.refl _ _) (c.trans h.symm) K le_sup_left ht
    rw [map_upper] at r
    intro j
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have q := e.rim_zero j.1.prop j.2.prop
    rw [r] at q
    exact (upper_entry _ _ j).symm.trans q
  · intro m
    choose w hw using fun j => (Contact.tag_span _).mp (m j)
    have u := across_congr_diag (s := P.step i) (I := J)
      (D.z_val i).symm ((P.step i).upper v) ((P.step i).upper w)
    refine Coset.Close.trans (Coset.close_mk.mpr ⟨(P.step i).upper w, ?_⟩) h
    rw [mul_assoc, mul_assoc]
    refine (Congr.refl ..).mul ((u.mp ?_).symm)
    let q := Ideal.Quotient.mk (J.comap (algebraMap A R))
    have e : (fun j => q (v j)) = q (D.tag i) • (fun j => q (w j)) := by
      funext j
      rw [Pi.smul_apply,smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hw j)
    rw [map_upper,map_upper,e]
    exact across_upper ..

end

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharP K p] [PerfectRing K p]
    {π : E ≃ E} {t : P.Panel → Tag p K}
    {x x' : (ofTag P π t).Framed} {i : P.Panel} {y y' : (ofTag P π t).String}
    {v v' : (P.step i).UpperIdx → WittVector p (unitBall K)}
    {a : unitBall K} {s r : ℝ}

/-- At short precision after depth `s`, just read a vector over the
ordinary ball. -/
lemma Feels.close_short
    (h : x.Feels i (depth p K (s+r)) y (WittVector.teichmuller p a • v))
    (ha : ‖a‖ = Real.exp (-s)) (hr : 0 ≤ r) (ht : (t i).α - p ∈ integralDepth p K r) :
    Coset.Close (depth p K (s+r)) (x.string.post i) (y.post i) ↔
      ∀ j, ‖WittVector.constantCoeff (v j)‖ ≤ Real.exp (-r) := by
  rw [h.close_iff, ofTag_tag, comap_depth]
  refine forall_congr' fun j => ?_
  rw [Pi.smul_apply,smul_eq_mul,Contact.tag_shift ha hr,Contact.short_tag ht]

open scoped Matrix in
lemma Feels.transfer_short {g : Gauge (P.size i) (P.Factors i) (WittVector p (unitBall K))}
    (h : x.Feels i (depth p K (s+r)) y (WittVector.teichmuller p a • v))
    (h' : x'.Feels i (depth p K (s+r)) y' (WittVector.teichmuller p a • v'))
    (ha : ‖a‖ = Real.exp (-s)) (hr : 0 ≤ r) (hrs : r ≤ s)
    (ht : (t i).α - p ∈ integralDepth p K r)
    (hg : Congr (depth p K (s+r)) (x'.lead i * Gauge.map (algebraMap _ _) g) (x.lead i))
    (hx : Coset.Close (depth p K (s+r)) (x.string.post i) (x'.string.post i))
    (hy : Coset.Close (depth p K (s+r)) (y.post i) (y'.post i))
    {R : Type} [CommRing R] (q : WittVector p (unitBall K) →+* R)
    (k : ∀ b, ‖WittVector.constantCoeff b‖ ≤ Real.exp (-r) → q b = 0) :
    q ∘ v' = (P.step i).rim (Gauge.map q g) *ᵥ (q ∘ v) := by
  apply Feels.transfer (((ofTag P π t).z_val i).symm) h h' hg hx hy
  · rw [comap_depth,ofTag_tag,Contact.tag_shift ha hr]
    exact (show integralDepth p K r ≤ _ from le_sup_left)
      (Contact.shallower hrs (Contact.depth_teich.mpr ha.le))
  · intro b
    rw [comap_depth,ofTag_tag,Contact.tag_shift ha hr,Contact.short_tag ht]
    exact k b

end OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed
