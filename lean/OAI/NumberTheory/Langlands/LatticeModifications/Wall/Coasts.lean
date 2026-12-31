module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Avenue
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Radio
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PatchRadio

/-!
# Separation of keys by their residual strings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

lemma Shape.Coast.open_stab (x : S.Coast) : IsOpen (x.stab : Set R.JAll) :=
  x.stab_isCO.isOpen

lemma Shape.Coast.compact_stab (x : S.Coast) : IsCompact (x.stab : Set R.JAll) :=
  x.stab_isCO.isCompact

private lemma finite_lower {I : Type} [Finite I] (d : I → ℝ) (h : ∀ i, 0 < d i) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, s ≤ d i := by
  let := Fintype.ofFinite I
  cases isEmpty_or_nonempty I
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
    exact ⟨d i, h i, fun j => hi j (Finset.mem_univ j)⟩

lemma Shape.Coast.separate {x y : S.Coast} {d : S.Depths}
    (h : (Scene.residual S F).Near d (x.radio F) (y.radio F))
    (hd : ∀ i j, 0 < d i j) : x = y := by
  funext i
  obtain ⟨s,p,l⟩ := finite_lower (d i) (hd i)
  rw [← F.station_radio (x i), ← F.station_radio (y i)]
  exact FieldOver.station_eq.mpr
    ⟨s,p,Tags.String.LinkBox.mono (Tags.String.link_iff.mpr (h i)) l⟩

-- Fast action lookup (also available for local use).
abbrev Scene.spinSMul (C : Scene S F) : SMul R.JAll C.Strings :=
  C.stringAction.toSMul

attribute [local instance 2000] Scene.spinSMul

lemma Scene.CrossNear.gauged {C' : Scene S F} {d : S.Depths}
    {x : C.Strings} {y : C'.Strings}
    (h : Scene.CrossNear d x y) (j : R.JAll) :
    Scene.CrossNear d (j • x) (j • y) where
  lat i k := (h.lat i k).smul (.refl ..)
  aux := h.aux

/-- Any two alignments to the same residual string permit making contact.
Move the second alignment by a stabilizer. -/
lemma Shape.Coast.align (z : S.Coast)
    {d : S.Depths} {x y : C.Strings} {i j k : R.JAll}
    (hx : Scene.CrossNear d (i⁻¹ • x) (z.radio F))
    (hy : Scene.CrossNear d (j⁻¹ • y) (z.radio F))
    (hk : k ∈ z.stab) :
    C.Near d x ((i * k * j⁻¹) • y) := by
  have hy' := hy.gauged k
  rw [← z.radio_traj, (z.mem_stab k).mp hk] at hy'
  have hh := (hx.trans hy'.symm).gauged i
  rw [smul_inv_smul] at hh
  rw [mul_smul,mul_smul]
  exact hh.near

lemma Shape.Coast.overlap {z z' : S.Coast}
    {d : S.Depths} {x : C.Strings} {i j : R.JAll}
    (hi : Scene.CrossNear d (i⁻¹ • x) (z.radio F))
    (hj : Scene.CrossNear d (j⁻¹ • x) (z'.radio F))
    (hd : ∀ k l, 0 < d k l) :
    z.traj (j⁻¹*i) = z' := by
  have hh := hi.gauged (j⁻¹*i)
  rw [← z.radio_traj, mul_smul, smul_inv_smul] at hh
  exact Shape.Coast.separate (hh.symm.trans hj).near hd

open MulOpposite

namespace Avenue

variable {D : Setting R} {v : Avenue D S}

lemma same_spot (hv : v.Valid) {i j} {t : ℝ} {x : C.Strings}
    {p q : R.JAll}
    (ht : 0 < t)
    (hi : Scene.CrossNear (t • v.w) (p⁻¹ • x) ((v.depot i).radio F))
    (hj : Scene.CrossNear (t • v.w) (q⁻¹ • x) ((v.depot j).radio F)) :
    i = j ∧ q⁻¹*p ∈ (v.depot i).stab := by
  have e := Shape.Coast.overlap hi hj (fun k l => mul_pos ht ((hv.native k).pos l))
  have ij : i = j := by
    by_contra ne
    exact hv.apart ne _ e
  subst j
  exact ⟨rfl, ((v.depot i).mem_stab _).mpr e⟩

namespace Batch

lemma hit_unique {I : Type*} {b : v.Batch I} {x : C.Strings} {d : D.D}
    (hv : v.Valid) (hb : b.Valid)
    {t : ℝ} (ht : 0 < t) {i j : I} {r s : ℝ}
    (hi : (b.basin i r).Hit x d t)
    (hj : (b.basin j s).Hit x d t) : i = j := by
  obtain ⟨p, (hp : op p • d ∈ b.label i),h⟩ := hi
  obtain ⟨q, hq,h'⟩ := hj
  obtain ⟨e,hpq⟩ := same_spot hv (i := b.spot i) (j := b.spot j) ht h h'
  by_contra ne
  refine Set.disjoint_left.mp (hb.apart ne e) ?_ hq
  rw [← (hb.ok i).2 _ hpq]
  change op (q⁻¹*p) • (op q • d) ∈ b.label i
  rw [← mul_smul, ← op_mul, mul_inv_cancel_left]
  exact hp

end Batch
end Avenue
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
