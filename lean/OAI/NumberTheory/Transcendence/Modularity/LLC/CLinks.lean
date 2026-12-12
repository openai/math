module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCore
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CBasicLinks
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CAdCalc
public import OAI.NumberTheory.Transcendence.Modularity.EC.Degree


@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open Matrix

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

variable {l m n : Lvl} {g h : GLAd}

namespace Scaled
variable (hg : Scaled m n g)

/-- The prescribed degree on a scaled arrow: adelic absolute determinant. -/
def degree : ℕ := (colSpan hg.right).index

lemma cast_degree : (hg.degree : ℚ) = (GLAd.detAbs g).val :=
  index_right _

lemma degree_eq_iff (d : ℕ) :
    hg.degree = d ↔ (GLAd.detAbs g).val = d := by
  rw [← cast_degree hg, Nat.cast_inj]

lemma degree_ne : hg.degree ≠ 0 := by simp [hg.degree_eq_iff]

lemma degree_pos : 0 < hg.degree := Nat.pos_of_ne_zero hg.degree_ne

lemma mem_K_iff (q) : g q ∈ GLq.K q ↔ ¬ q.val ∣ hg.degree :=
  mem_K_of_degree hg.whole_right q _ hg.cast_degree.symm

lemma degree_eq_one : hg.degree = 1 ↔ g ∈ GLAd.K := by
  constructor
  · intro h; exact (GLAd.mem_K _).mpr fun q =>
      (hg.mem_K_iff q).mpr (by simp [h,q.prop.not_dvd_one])
  · intro h; simp [hg.degree_eq_iff,GLAd.detAbs_K h]

@[simp] lemma degree_one (e : m ≤ n) : (Scaled.one e).degree = 1 :=
  degree_eq_one _ |>.mpr (one_mem _)

lemma degree_mul (hh : Scaled l m h) :
    (hg.mul hh).degree = hg.degree * hh.degree := by simp [degree_eq_iff, cast_degree]

lemma degree_congr {u v} (hh : Scaled u v h) (e : g = h) :
    hg.degree = hh.degree := by simp [degree_eq_iff, cast_degree,e]

end Scaled

variable {R S : Type} [CommRing R] [CommRing S]

/-- Compatibility on a scaled arrow, including degree. -/
structure Links (α : Mark n R) (β : Mark m R) (hg : Scaled m n g)
    (φ : α.E.Hom β.E) : Prop extends BasicLinks α β hg φ where
  hasDegree : φ.HasDegree hg.degree

variable {α : Mark n R} {β : Mark m R} {γ : Mark l R}
variable {φ : α.E.Hom β.E} {ψ : β.E.Hom γ.E} {hg : Scaled m n g} {hh : Scaled l m h}

namespace Links

lemma degree [Nontrivial R] (H : Links α β hg φ) : φ.degree = hg.degree :=
  H.hasDegree.degree

lemma cast_degree [Nontrivial R] (H : Links α β hg φ) :
    (φ.degree : ℚ) = (GLAd.detAbs g).val := by rw [H.degree, hg.cast_degree]

lemma ne_zero [Nontrivial R] (H : Links α β hg φ) : φ ≠ 0 :=
  H.hasDegree.ne_zero hg.degree_ne

lemma mk' (b : BasicLinks α β hg φ) {d : ℕ} (hf : φ.HasDegree d)
    (hd : (d : ℚ) = (GLAd.detAbs g).val) :
    Links α β hg φ :=
  ⟨b,by rw [(hg.degree_eq_iff d).mpr hd.symm]; exact hf⟩

lemma finite (H : Links α β hg φ) : IsFinite φ.mor.hom :=
  H.hasDegree.finite hg.degree_ne

lemma flat (H : Links α β hg φ) : Flat φ.mor.hom :=
  H.hasDegree.flat hg.degree_ne

lemma surjective (H : Links α β hg φ) : Surjective φ.mor.hom :=
  H.hasDegree.surjective hg.degree_ne

lemma isIso (H : Links α β hg φ) (hk : g ∈ GLAd.K) : IsIso φ.mor.hom :=
  EC.Hom.hasDegree_one.mp (by rw [← hg.degree_eq_one.mpr hk]; exact H.hasDegree)

lemma cast (H : Links α β hg φ) {α' : Mark n R} {β' : Mark m R}
    (e : α = α') (f : β = β') :
    Links α' β' hg (φ.cast (congrArg _ e) (congrArg _ f)) := by
  subst α' β'; exact H

lemma congr (H : Links α β hg φ) {hh : Scaled m n h} (e : g = h) :
    Links α β hh φ := by subst h; exact H

lemma map_of_bijective (H : Links α β hg φ) (f : R →+* S) (hf : Function.Bijective f) :
    Links (α.map f) (β.map f) hg (φ.map f) :=
  ⟨H.toBasicLinks.map_of_bijective f hf,H.hasDegree.map f⟩

lemma refl (α : Mark n R) :
    Links α α (Scaled.one le_rfl) 1 :=
  ⟨.refl _,by rw [Scaled.degree_one le_rfl]; exact EC.Hom.one_hasDegree⟩

lemma restrict (α : Mark n R) (e : m ≤ n) :
    Links α (α.restrict e) (Scaled.one e) (1 : α.E.End) :=
  ⟨.restrict _ _,by rw [Scaled.degree_one e]; exact EC.Hom.one_hasDegree⟩

lemma restrict_target (H : Links α β hg φ) (e : l ≤ m) :
    Links α (β.restrict e) (hg.mono_left e) φ :=
  ⟨H.toBasicLinks.restrict_target e, H.hasDegree⟩

lemma restrict_source (e : l ≤ n) (hh : Scaled m l g) :
    Links (α.restrict e) β hh φ ↔ Links α β (hh.mono_right e) φ :=
  ⟨fun H => ⟨(BasicLinks.restrict_source e hh).mp H.toBasicLinks,H.hasDegree⟩,
   fun H => ⟨(BasicLinks.restrict_source e hh).mpr H.toBasicLinks,H.hasDegree⟩⟩

end Links

lemma Mark.change_col_K (α : Mark n R) (k : GLAd.K) (x) :
    (α.change (GLAd.red n k)).col x = α.col ((GLAd.integral k).val *ᵥ x) :=
  α.change_col _ _ (map_integral n k) _

lemma colLink_K (k : GLAd.K) (e : m ≤ n) :
    ColLink α β (Scaled.of_mem e k.property) φ ↔
      ∀ v, φ.pt (((α.restrict e).change (GLAd.red m k)).mark v) = β.mark v := by
  rw [← Mark.equiv_col]
  simp only [ColLink,Scaled.left_K k,Mark.change_col_K,Mark.restrict_col,smul_mulVec]

lemma links_of_iso {i : α.E.Iso β.E}
    (hk : g ∈ GLAd.K) (H : ColLink α β hg i.hom) :
    Links α β hg i.hom :=
  ⟨BasicLinks.of_injective i.pt.injective H,
    by rw [hg.degree_eq_one.mpr hk]; exact EC.Hom.hasDegree_one.mpr inferInstance⟩

lemma Mark.Iso.links_K (k : GLAd.K) (e : m ≤ n)
    (i : ((α.restrict e).change (GLAd.red m k)).Iso β) :
    Links α β (Scaled.of_mem e k.property) i.iso.hom :=
  links_of_iso k.property ((colLink_K k e).mpr i.hom_pt_mark)

lemma Mark.Iso.links_restrict (e : m ≤ n) (i : (α.restrict e).Iso β) :
    Links α β (Scaled.one e) i.iso.hom :=
  links_of_iso (one_mem _) ((ColLink.one e).mpr i.hom_pt_mark)

lemma Mark.Iso.links {β : Mark n R} (i : α.Iso β) :
    Links α β (Scaled.one le_rfl) i.iso.hom :=
  links_of_iso (one_mem _) (ColLink.one_self.mpr i.hom_pt_mark)

lemma Links.change (k : GLAd.K) (e : m ≤ n) (α : Mark n R) :
    Links α ((α.restrict e).change (GLAd.red m k))
      (Scaled.of_mem e k.property) (1 : α.E.End) :=
  ⟨BasicLinks.of_injective (fun x y h => by simpa using! h)
    ((colLink_K k e).mpr fun _ => EC.Hom.one_pt _),
    by rw [(Scaled.of_mem e k.property).degree_eq_one.mpr k.property]; exact EC.Hom.one_hasDegree⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC
