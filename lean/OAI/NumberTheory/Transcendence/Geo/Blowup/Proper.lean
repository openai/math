module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Projection
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Colon

/-! # Projective embeddings of blowups

If sections of some line bundle generate a center, the corresponding
map of the blowup into relative projective space is a closed immersion.
We argue by identifying the scheme-theoretic image: the incidence equations
descend to the image, implying that the center pulls back to a locally
principal ideal; a schematic density argument using the annihilator of this
ideal then shows it's Cartier.

Consequently blowups with finite-type center are proper. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

variable {T U : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle.Reg

variable {L : T.Line} {s t : T.Raw}

lemma zero_of_ker (h : L.Reg s) (p : U ⟶ T) (hp : p.ker = ⊥) (hs : p.rawMap s = 0) :
    s = 0 := by
  obtain ⟨I,e⟩ := Scheme.IdealSheafData.exists_ideal_line h
  have hi : I ≤ p.ker :=
    (p.le_ker_iff_stalk I).mpr fun x ↦ by
      rw [e, Ideal.span_le, Set.singleton_subset_iff]
      exact RingHom.mem_ker.mpr (congrFun hs x)
  have hb : I = ⊥ := le_bot_iff.mp (hi.trans hp.le)
  funext y
  have hy := (e y).symm
  rw [hb, Scheme.IdealSheafData.stalk_bot] at hy
  exact Ideal.span_singleton_eq_bot.mp hy

lemma eq_of_ker (h : L.Reg s) (ht : L.Reg t) (p : U ⟶ T)
    (hp : p.ker = ⊥) (e : p.rawMap s = p.rawMap t) : s = t :=
  sub_eq_zero.mp ((h.sub ht).zero_of_ker p hp (by rw [map_sub, e, sub_self]))

end OAI.NumberTheory.Transcendence.LineBundle.Reg

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {ι : Type}

namespace PSpace.Incidence

variable {L : T.Line} {s : ι → T.Raw} {f : T ⟶ PSpace ι}

lemma of_ker (p : U ⟶ T) (hp : p.ker = ⊥) (hs : ∀ i, L.Reg (s i))
    (h : Incidence (p ≫ f) (fun i ↦ p.rawMap (s i))) :
    Incidence f s := by
  intro i j
  refine ((hs i).mul ((reg_X j).pull f)).eq_of_ker ((hs j).mul ((reg_X i).pull f)) p hp ?_
  rw [map_mul, map_mul, ← RingHom.comp_apply _ _ (X j),
    ← RingHom.comp_apply _ _ (X i), ← Hom.comp_rawMap]
  exact h i j

lemma exists_reg_scale (h : Incidence f s) (hs : ∀ i, L.Reg (s i)) :
    ∃ a : T.Raw, (L / f.lineMap (O1 ι)).Reg a ∧ ∀ i, a * f.rawMap (X i) = s i := by
  obtain ⟨a,e⟩ := h.exists_scale
  refine ⟨a,fun x ↦ ?_,e⟩
  obtain ⟨i,hi⟩ := (hasCoords_pull_X f).exists_isUnit x
  apply OAI.NumberTheory.Transcendence.LineBundle.RegAt.of_mul _ (((reg_X i).pull f) x) hi
  rw [mul_div_cancel, mul_comm _ a, e]
  exact hs i x

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.span_mul
    (h : L.Generates s) (a : T.Raw) (x : T) :
    Ideal.span (Set.range fun i ↦ a x * s i x) = Ideal.span {a x} := by
  obtain ⟨i,hi⟩ := h.exists_isUnit x
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · rw [← Ideal.span_singleton_mul_right_unit hi (a x)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)

lemma isCartier (h : Incidence f s) (hs : ∀ i, L.Reg (s i))
    {I : T.IdealSheafData} (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (p : U ⟶ T) (hp : p.ker = ⊥) (hc : (I.comap p).IsCartier) :
    I.IsCartier := by
  obtain ⟨a,ha,ea⟩ := h.exists_reg_scale hs
  have e (x) : I.stalk x = Ideal.span {a x} := by
    simp_rw [he, ← ea]
    exact (generates_pull_X f).span_mul a x
  exact isCartier_of_comap p hp hc (fg_line ha e) (fun x ↦ ⟨_,e x⟩)

end PSpace.Incidence

private lemma ker_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) : f.toImage.ker = ⊥ := by
  have ke : f.imageι.ker = f.ker := f.ker.ker_subschemeι
  let i := f.toImage.imageι
  have le : (i ≫ f.imageι).ker ≤ f.imageι.ker := by
    rw [ke]
    have e : f.toImage.toImage ≫ i ≫ f.imageι = f := by simp [i]
    exact (map_bot _).ge.trans (((map_gc _).monotone_u bot_le).trans
      ((Hom.ker_comp _ _).ge.trans (congrArg Hom.ker e).le))
  let a := IsClosedImmersion.lift _ _ le
  have e : a ≫ i = 𝟙 _ := by
    rw [← cancel_mono f.imageι, Category.assoc, Category.id_comp]
    exact IsClosedImmersion.lift_fac ..
  apply le_bot_iff.mp
  have ei : i.ker = f.toImage.ker := f.toImage.ker.ker_subschemeι
  rw [← ei, ← map_bot i]
  exact ((map_gc _).monotone_u bot_le).trans
    ((Hom.ker_comp a i).ge.trans (by rw [e, ← map_bot, IdealSheafData.map_id]))

namespace Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {L : X.Line} {s : ι → X.Raw} {g : Y ⟶ PSpace ι}

private lemma iso_image (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i)))
    (j : T ⟶ X ⨯ PSpace ι) [Mono j] (q : Y ⟶ T)
    (hq : q.ker = ⊥) (e : q ≫ j = prod.lift p g) :
    IsIso q := by
  let r := j ≫ prod.fst
  let t := j ≫ prod.snd
  have er : q ≫ r = p := by unfold r; rw [← Category.assoc, e, prod.lift_fst]
  have et : q ≫ t = g := by unfold t; rw [← Category.assoc, e, prod.lift_snd]
  have hi : PSpace.Incidence t (fun i ↦ r.rawMap (s i)) := by
    refine .of_ker q hq (fun i ↦ (hs i).pull r) ?_
    simp only [et, ← RingHom.comp_apply, ← Hom.comp_rawMap, er]
    exact hg
  have hc := hi.isCartier (fun i ↦ (hs i).pull r) (stalk_comap_span he r)
    q hq (by rw [← comap_comp, er]; exact h.isCartier)

  obtain ⟨a,ea,-⟩ := h.universal r hc
  change a ≫ p = r at ea
  have ag := hg.comp a
  simp only [← RingHom.comp_apply, ← Hom.comp_rawMap, ea] at ag
  have ea' : a ≫ g = t :=
    ag.unique hi (fun x ↦ (stalk_comap_span he r x) ▸ hc.principal x)
  refine ⟨a, h.unique h.isCartier (by rw [Category.assoc, ea]; exact er)
    (Category.id_comp _), ?_⟩
  rw [← cancel_mono j, Category.assoc, e, Category.id_comp]
  exact prod.hom_ext (by rw [Category.assoc, prod.lift_fst]; exact ea)
    (by rw [Category.assoc, prod.lift_snd]; exact ea')

theorem isClosedImmersion_incidence (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i))) :
    IsClosedImmersion (prod.lift p g) := by
  have := iso_image h hs he hg (prod.lift p g).imageι _ (ker_toImage _) (Hom.toImage_imageι _)
  rw [← (prod.lift p g).toImage_imageι]
  infer_instance

lemma isProjective_of_span [Finite ι] (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    IsProjective p := by
  obtain ⟨g,hg,-⟩ := h.exists_incidence hs he
  exact ⟨ι,‹_›,g,h.isClosedImmersion_incidence hs he hg⟩

lemma _root_.AlgebraicGeometry.Scheme.IdealSheafData.FG.exists_span_raw
    [IsAffine X] (hf : I.FG) :
    ∃ (n : ℕ) (s : Fin n → X.Raw), (∀ i, (1 : X.Line).Reg (s i)) ∧
      (∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨n,z,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (hf U)
  change Ideal.span (Set.range z) = I.ideal U at e
  refine ⟨n,fun i ↦ X.rawOf ⊤ (z i),
    fun i x ↦ (X.regOn_rawOf ⊤ (z i) x trivial).line, fun x ↦ ?_⟩
  rw [← map_germOs_ideal I U x trivial, ← e, Ideal.map_span, ← Set.range_comp]
  simp only [X.rawOf_apply _ (show x ∈ (⊤ : X.Opens) from trivial)]
  rfl

lemma isProjective_of_isAffine [IsAffine X] (h : I.IsBlowup p) (hf : I.FG) :
    IsProjective p := by
  obtain ⟨_,_,hs,e⟩ := hf.exists_span_raw
  exact h.isProjective_of_span hs e

theorem proper (h : I.IsBlowup p) (hf : I.FG) : IsProper p := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) X.affineCover).mpr
    (fun i ↦ ?_)
  have := (h.baseChangeFlat (.of_hasPullback p (X.affineCover.f i))).isProjective_of_isAffine
    (hf.comap _)
  exact IsProjective.isProper (pullback.snd p (X.affineCover.f i))

end Scheme.IdealSheafData.IsBlowup

end AlgebraicGeometry
