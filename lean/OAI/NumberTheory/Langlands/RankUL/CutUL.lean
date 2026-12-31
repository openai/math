module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutPi
public import OAI.NumberTheory.Langlands.RankUL.ULHom

/-!
# Rank ultraproducts on cuts

Representatives are cuts on the product PP-system, i.e. uniformly coordinate
bounded families of cuts. Every limit cut lifts. Passing to classes `Q.cut`
is an abbreviation for `Cut.map Q.cutHom`, so preserves algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RankUL
open Filter Topology ArithmeticIntersections.Packet

variable {ι : Type} {U : UFrame ι} {T : RankPP Mat ℝ}

section
variable {S : ι → PP Mat} {L : ∀ i, (S i).Length ℝ}
    (Q : RankUL U L T)

/-- Projection from the product (as a PP-system). -/
def cutHom : (PP.pi S).Hom T := Q.toHom

@[simp] theorem cutHom_app {a : Mat} (p : (PP.pi S).pred a) :
    Q.cutHom p = Q.cls p := rfl

/-- Class of a family of cuts. -/
abbrev cut (X : Cut (PP.pi S)) : Cut T :=
  X.map Q.cutHom

/-- Class of a family of intervals. -/
abbrev ivl (I : Ivl (PP.pi S)) : Ivl T :=
  I.map Q.cutHom

theorem tendsto_cut_len (X : Cut (PP.pi S)) :
    Tendsto (fun i => (X.ev i).len (L i)) U.f (𝓝 (Q.cut X).rk) := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp
  exact Q.tendsto_len p

theorem cut_surj : Function.Surjective Q.cut := by
  rintro X
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  obtain ⟨q, rfl⟩ := Q.surj p
  exact ⟨Cut.place e q, by simp⟩

theorem cut_surj_has (I : Ivl (PP.pi S)) {Y : Cut T} (h : (Q.ivl I).Has Y) :
    ∃ X, I.Has X ∧ Q.cut X = Y := by
  obtain ⟨X, rfl⟩ := Q.cut_surj Y
  refine ⟨I.clamp X, I.has_clamp _, ?_⟩
  simp only [Cut.map_clamp]
  exact h.clamp_eq

theorem cut_surj_in {Y : Cut T} {s} (h : Y.In s) :
    ∃ X, X.In s ∧ Q.cut X = Y := by
  have h' : (Q.ivl (Cut.axis Y.keys).ivl).Has Y := by simp [Ivl.Has, Cut.le_axis, Y.in_keys]
  obtain ⟨X, hX, e⟩ := Q.cut_surj_has _ h'
  exact ⟨X, (Cut.le_axis.mp hX.2).mono (Cut.in_iff.mp h), e⟩

theorem ivl_surj : Function.Surjective Q.ivl := by
  rintro ⟨x, y, h⟩
  obtain ⟨Y, rfl⟩ := Q.cut_surj y
  have h' : (Q.ivl Y.ivl).Has x := by simpa [Ivl.Has]
  obtain ⟨X, hX, rfl⟩ := Q.cut_surj_has _ h'
  exact ⟨⟨X, Y, hX.2⟩, rfl⟩

variable {I J : Ivl (PP.pi S)} {X Y : Cut (PP.pi S)}

theorem cut_le (h : ∀ᶠ i in U.f, X.ev i ≤ Y.ev i) :
    Q.cut X ≤ Q.cut Y := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := X.exists_joint Y
  simp only [Cut.map_place, Cut.place_le_place, evHom_app, cutHom_app] at h ⊢
  exact Q.cls_le h

theorem cut_congr (h : ∀ᶠ i in U.f, X.ev i = Y.ev i) :
    Q.cut X = Q.cut Y :=
  le_antisymm (Q.cut_le (h.mono fun _ e => e.le)) (Q.cut_le (h.mono fun _ e => e.ge))

theorem ivl_congr (h : ∀ᶠ i in U.f, I.ev i = J.ev i) :
    Q.ivl I = Q.ivl J :=
  Ivl.ext (Q.cut_congr (h.mono fun _ e => congrArg Ivl.lo e))
    (Q.cut_congr (h.mono fun _ e => congrArg Ivl.hi e))

theorem has_cut (h : ∀ᶠ i in U.f, (I.ev i).Has (X.ev i)) :
    (Q.ivl I).Has (Q.cut X) :=
  ⟨Q.cut_le (h.mono fun _ e => e.1), Q.cut_le (h.mono fun _ e => e.2)⟩

theorem cut_rel (h : ∀ᶠ i in U.f, (X.ev i).Rel (I.ev i) (J.ev i)) :
    (Q.cut X).Rel (Q.ivl I) (Q.ivl J) := by
  rw [Cut.Rel, ivl, ivl, ← Ivl.map_prod]
  apply Q.has_cut
  simpa only [Cut.Rel, Ivl.map_prod] using h

theorem cut_hom (h : ∀ᶠ i in U.f, (X.ev i).Hom (I.ev i) (J.ev i)) :
    (Q.cut X).Hom (Q.ivl I) (Q.ivl J) where
  rel := Q.cut_rel (h.mono fun _ e => e.rel)
  dom := by
    rw [cut, ivl, ← Cut.map_dom, Ivl.map_hi]
    apply Q.cut_congr
    simpa only [Cut.map_dom, Ivl.map_hi] using h.mono fun _ e => e.dom
  mulVal := by
    rw [cut, ivl, ← Cut.map_mulVal, Ivl.map_lo]
    apply Q.cut_congr
    simpa only [Cut.map_mulVal, Ivl.map_lo] using h.mono fun _ e => e.mulVal

theorem cut_iso (h : ∀ᶠ i in U.f, (X.ev i).Iso (I.ev i) (J.ev i)) :
    (Q.cut X).Iso (Q.ivl I) (Q.ivl J) where
  hom := Q.cut_hom (h.mono fun _ e => e.hom)
  rev_hom := by
    rw [cut, ← Cut.map_rev]
    apply Q.cut_hom
    simpa only [Cut.map_rev] using h.mono fun _ e => e.rev_hom

theorem cut_map_piHom {P : PP Mat} (F : ∀ i, P.Hom (S i)) (X : Cut P) :
    Q.cut (X.map (piHom F)) = X.map (Q.lift F) := by
  rw [cut, ← Cut.map_comp]
  rfl

theorem ivl_map_piHom {P : PP Mat} (F : ∀ i, P.Hom (S i)) (I : Ivl P) :
    Q.ivl (I.map (piHom F)) = I.map (Q.lift F) := by
  rw [ivl, ← Ivl.map_comp]
  rfl

end

section

variable {S : ι → RankPP Mat ℝ} (Q : RankPP.UL U S T)
local notation "P" => PP.pi (fun i => RankPP.toPP (S i))

theorem tendsto_cut_rk (X : Cut P) :
    Tendsto (fun i => (X.ev i).rk) U.f (𝓝 (Q.cut X).rk) :=
  Q.tendsto_cut_len X

theorem tendsto_cut_gap (X Y : Cut P) :
    Tendsto (fun i => (X.ev i).gap (Y.ev i)) U.f (𝓝 ((Q.cut X).gap (Q.cut Y))) := by
  simpa only [Cut.gap, Cut.map_inf] using
    (Q.tendsto_cut_rk X).sub (Q.tendsto_cut_rk (X ⊓ Y))

theorem tendsto_cut_dist (X Y : Cut P) :
    Tendsto (fun i => dist (X.ev i) (Y.ev i)) U.f (𝓝 (dist (Q.cut X) (Q.cut Y))) :=
  (Q.tendsto_cut_gap X Y).add (Q.tendsto_cut_gap Y X)

theorem tendsto_ivl_rk (I : Ivl P) :
    Tendsto (fun i => (I.ev i).rk) U.f (𝓝 (Q.ivl I).rk) :=
  (Q.tendsto_cut_rk I.hi).sub (Q.tendsto_cut_rk I.lo)

theorem tendsto_ivl_size (I : Ivl P) (X : Cut P) :
    Tendsto (fun i => (I.ev i).size (X.ev i)) U.f (𝓝 ((Q.ivl I).size (Q.cut X))) :=
  (Q.tendsto_cut_rk X).sub (Q.tendsto_cut_rk I.lo)

theorem cut_le_iff {X Y : Cut P} :
    Q.cut X ≤ Q.cut Y ↔ Tendsto (fun i => (X.ev i).gap (Y.ev i)) U.f (𝓝 0) := by
  rw [← gap_eq_zero, Cut.gap_eq_gap]
  exact ⟨fun h => h ▸ Q.tendsto_cut_gap X Y, tendsto_nhds_unique (Q.tendsto_cut_gap X Y)⟩

theorem cut_eq_iff {X Y : Cut P} :
    Q.cut X = Q.cut Y ↔ Tendsto (fun i => dist (X.ev i) (Y.ev i)) U.f (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ Q.tendsto_cut_dist X Y, tendsto_nhds_unique (Q.tendsto_cut_dist X Y)⟩

end

section

variable {S : PP Mat} {L : ι → S.Length ℝ} (Q : RankUL U L T)

theorem cut_rep (X : Cut S) : Q.cut (X.rep ι) = X.map Q.diag :=
  Q.cut_map_piHom (fun _ => .id S.toRawPP) X

theorem ivl_rep (I : Ivl S) : Q.ivl (I.rep ι) = I.map Q.diag :=
  Q.ivl_map_piHom (fun _ => .id S.toRawPP) I

@[simp] theorem rk_map_diag {S : RankPP Mat ℝ}
    (Q : RankPP.UL U (fun _ => S) T) (X : Cut S) :
    (X.map Q.diag).rk = X.rk := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp

end

end OAI.NumberTheory.Langlands.RankUL
