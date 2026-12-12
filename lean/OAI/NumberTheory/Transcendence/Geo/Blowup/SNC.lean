module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # Blowing up a stratum -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

open Hom AffineSpace

universe u

variable {S X Y : Scheme.{u}} {I : X.IdealSheafData}
  {p : Y ⟶ X} {f : X ⟶ S} {ι : Type*}

lemma snc_singleton (h : I.IsBlowup p) (hc : f.SmoothIdeal I) [Smooth f]
    (κ : Type*) [Subsingleton κ] : (p ≫ f).SNC (fun _ : κ ↦ I.comap p) := by
  rw [snc_iff]
  intro y
  by_cases hy : y ∈ (I.comap p).support
  · obtain ⟨a,ha,e⟩ := h.exceptional_coord hc y hy
    exact .of_coord (fun _ ↦ h.isCartier.fg.fgAt _) ha
      (Function.injective_of_subsingleton (fun _ ↦ ())) (fun _ ↦ e)
  · exact .of_inactive (fun _ ↦ hy) (h.smoothAt hc (f.smoothAt _))

private lemma fgSup [Finite ι] {D : ι → X.IdealSheafData} (h : ∀ i, (D i).FG) :
    (iSup D).FG := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction (p := FG) fg_bot (fun _ a _ b ↦ a.sup b) (fun i _ ↦ h i)

lemma snc_stratum (h : I.IsBlowup p) {D : ι → X.IdealSheafData}
    (hd : f.SNC D) (s : Set ι) (he : I = ⨆ i : s, D i.val) :
    (p ≫ f).SNC (fun j : Option {i // i ∉ s} ↦
      (j.elim I (fun i ↦ D i.val)).comap p) := by
  have := hd.finite
  have hf : I.FG := he.symm ▸ fgSup (fun _ ↦ hd.fg _)
  rw [snc_iff]
  intro y
  obtain ⟨z,hz,ez⟩ := hd.coord (p y)
  let C := (Subtype.val : active (p y) D → ι) ⁻¹' s
  have ex : ∃ w : active (p y) D → Y.Os y, (p ≫ f).Coord y w ∧
      (∀ i ∉ C, w i = p.mapOs y (z i)) ∧
      (p y ∈ I.support → ∃ i ∈ C, (I.comap p).stalk y = Ideal.span {w i}) := by
    by_cases hy : p y ∈ I.support
    · have e : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val) := by
        rw [he, stalk_iSup, Ideal.span_range_eq_iSup]
        apply le_antisymm
        · refine iSup_le fun i ↦ ?_
          have hi : D i.val ≤ I := (le_iSup (fun j : s ↦ D j.val) i).trans he.ge
          have hy' : p y ∈ (D i.val).support := by
            rw [mem_support_iff_stalk_ne_top] at hy ⊢
            exact ne_top_of_le_ne_top hy (stalk_mono hi _)
          exact le_iSup_of_le ⟨⟨_,hy'⟩, i.2⟩ (ez ⟨_,hy'⟩).le
        · exact iSup_le (fun i ↦ le_iSup_of_le ⟨_,i.2⟩ (ez i.1).ge)
      obtain ⟨k,hk,w,ew,hw,e'⟩ := h.exists_coord y (hf.fgAt _) hz e
      exact ⟨w,hw,fun i hi ↦
        (blowCoords_notMem _ _ _ hi).symm.trans (congrFun ew i),
        fun _ ↦ ⟨k,hk,e'⟩⟩
    · exact ⟨_,hz.precomp (h.etaleAt hy).smoothAt,fun _ _ ↦ rfl,fun h' ↦ False.elim (hy h')⟩
  obtain ⟨w,hw,we,wex⟩ := ex
  classical
  let r : active (p y) D → Option {i // i ∉ s} :=
    fun i ↦ if hi : i.val ∈ s then none else some ⟨_,hi⟩
  let D' := fun j : Option {i // i ∉ s} ↦ (j.elim I (fun i ↦ D i.val)).comap p
  have fg (j) : (D' j).FG := by
    cases j with
    | none => exact h.isCartier.fg
    | some j => exact (hd.fg j.val).comap p

  have ee (j : active y D') : ∃ i, r i = j.val ∧
      (D' j.val).stalk y = Ideal.span {w i} := by
    rcases j with ⟨_ | j,hj⟩
    · change y ∈ (I.comap p).support at hj
      rw [support_comap] at hj
      obtain ⟨i,hi,e⟩ := wex hj
      exact ⟨i,dite_eq_left (show i.val ∈ s from hi),e⟩
    · change y ∈ ((D j.val).comap p).support at hj
      rw [support_comap] at hj
      let i : active (p y) D := ⟨j.val,hj⟩
      refine ⟨i,dite_eq_right (show i.val ∉ s from j.2),?_⟩
      change ((D i.val).comap p).stalk y = _
      rw [stalk_comap, ez i, Ideal.map_span, Set.image_singleton, we i j.2]
  choose a ha ea using ee
  exact .of_coord (D := D') (fun i ↦ (fg i.val).fgAt y) hw
    (fun {i j} e ↦ Subtype.ext ((ha i).symm.trans ((congrArg r e).trans (ha j)))) ea

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
