module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pull
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Leakage and separation on a tower window

Compare a reduced negative cut to a piece of the shifted old lattice.
At the new window, its protrusion beyond that piece is bounded by an
old-bar defect. And a slightly higher positive cut misses that piece if
its weight separates the old-lattice levels even after translation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi

open OAI.NumberTheory.HeckeWeil.AR Stage Obj Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {N L R S K : T.Lat} {A B : T.Sub}

/-- N is the new lattice, R a shift of the old lattice. -/
structure Weighted (N : T.Lat) (A : T.Sub) (R : T.Lat) : Prop where
  lower ⦃x⦄ : x ∈ A → x ∈ R → x ∈ N
  upper ⦃x⦄ : x ∈ N → ∃ a ∈ A, a ∈ N ∧ x - a ∈ R

lemma Weighted.down (h : Weighted N A R) (d) : Weighted (N.down d) A (R.down d) where
  lower {x} hx hx' := by
    obtain ⟨y,hy,rfl⟩ := Lat.mem_down.mp hx'
    exact Lat.roll_mem_down.mpr (h.lower ((A.roll_mem ..).mp hx) hy)
  upper {x} hx := by
    obtain ⟨y,hy,rfl⟩ := Lat.mem_down.mp hx
    obtain ⟨a,ha,hb,hc⟩ := h.upper hy
    exact ⟨_, (A.roll_mem ..).mpr ha, Lat.roll_mem_down.mpr hb,
      by rw [← map_sub]; exact Lat.roll_mem_down.mpr hc⟩

lemma Weighted.shield (h : Weighted N A R) (d) (sep : S ≤ R.down d) :
    A.cut N (N.down d) ⊓ S.cut N (N.down d) = ⊥ := by
  refine bot_unique ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hz.1
  obtain ⟨y,hy,e⟩ := Lat.mem_cut.mp hz.2
  obtain ⟨a,ha,hb,hc⟩ := (h.down d).upper ((N.cls_eq_cls ..).mp e.symm)
  rw [Cut.mem_bot, Lat.cls_eq_zero]
  have hx' : x.val - a ∈ R.down d := by
    simpa [sub_right_comm x.val y.val a] using (R.down d).add_mem hc (sep hy)
  have ha' := (h.down d).lower (A.sg.sub_mem hx ha) hx'
  simpa using (N.down d).add_mem ha' hb

lemma leak (h : Weighted N A R) (hle : N ≤ L) (K : T.Lat) (B : T.Sub) :
    gap (B.cut N K) (R.cut N K) ≤ len (A.cut L R ⊓ B.cut L R) := by
  let K' := K ⊓ R
  have h₁ : K' ≤ K := inf_le_left
  have h₂ : K' ≤ R := inf_le_right
  let f := Lat.trim (le_refl N) h₁
  have hfB : f.map (B.cut N K') = B.cut N K := B.rigid.cut_right h₁
  have hfR : f.map (R.cut N K') = R.cut N K := R.rigid.cut_right h₁
  rw [← hfB, ← hfR]
  refine (f.gap_map_le_map ..).trans ?_

  let g := Lat.trim hle h₂
  have hg : g.ker = R.cut N K' := Lat.ker_trim hle h₂
  rw [← hg, ← Hom.len_map]
  refine len_mono ?_
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Hom.mem_map.mp hz
  obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hw
  obtain ⟨a,ha,hb,hc⟩ := h.upper x.prop
  rw [show g = _ from rfl, Lat.trim_cls]
  refine ⟨Sub.mem_cut.mpr ⟨⟨a,hle hb⟩,ha,?_⟩, Sub.mem_cut.mpr ⟨_,hx,rfl⟩⟩
  exact ((L.cls_eq_cls ..).mpr hc).symm

lemma leak_long (h : Weighted N A R) (hle : N ≤ L) (hS : S ≤ R) (K : T.Lat)
    (split : len (A.cut L R) + len (B.cut L R) = len (⊤ : (L.window R).Cut)) :
    gap (B.cut N K) (R.cut N K) ≤ gap ⊤ (A.cut L S ⊔ B.cut L S) := by
  let f := Lat.trim (le_refl L) hS
  refine (leak h hle K B).trans ?_
  have e : len (A.cut L R ⊓ B.cut L R) = gap ⊤ (A.cut L R ⊔ B.cut L R) := by
    rw [gap, top_inf_eq]
    exact eq_sub_of_add_eq ((len_val ..).trans split)

  have ha : f.map (A.cut L S) = A.cut L R := A.rigid.cut_right hS
  have hb : f.map (B.cut L S) = B.cut L R := B.rigid.cut_right hS
  have ht : f.map ⊤ = ⊤ := f.map_top.trans (Hom.range_eq_top.mpr (Lat.trim_surj _ _ le_sup_left))
  rw [e]
  simpa only [ht, Hom.map_sup, ha, hb] using f.gap_map_le_map ⊤ (A.cut L S ⊔ B.cut L S)

end Chi
end OAI.NumberTheory.ShaFiniteness
