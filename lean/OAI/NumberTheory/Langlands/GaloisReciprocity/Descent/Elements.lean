module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Packet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Returns
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey

import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.FiniteInd
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.InertiaIndex

/-! Local operations on pointwise matches. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

open Extensions
open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P : Param (ZF K e)}
  {u : FinPlace F}
  {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}

lemma ReadAt.matchAt (h : ReadAt ι X P u) : MatchAt ι X P u := by
  refine ⟨h.1, eq_of_pos_power (P.zero_notMem_roots _) ?_ ?_⟩
  · simp [FRep.gFrobRoots]
  · intro n _
    rw [Param.gFrobRoots, Param.powerSum_roots, Multiset.powerSum_map,
      FRep.gFrobRoots, FRep.powerSum_roots, h.2]

namespace MatchAt

lemma of_iso (h : MatchAt ι X P u) (hi : Y.Iso X) : MatchAt ι Y P u := by
  unfold MatchAt FRep.gFrobRoots
  rw [hi.roots]
  exact h

open WeilDegree

private lemma gal_inertia {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {g : LocalWeil L} (hg : g ∈ inertia _) :
    LocalWeil.toGalois L g ∈ AbsGal.inertia L := by
  apply (AbsGal.mem_inertia _ _).mpr
  apply Multiplicative.toAdd.injective
  rw [LocalWeil.degree_toGalois, ← LocalWeil.deg_eq, (mem_inertia _).mp hg]
  simp

variable (K e ι) in
lemma artin [SatakeAPI K] [LocCompatible K] (ho : X.OpenKer) (hu : X.UnramifiedAt u) :
    MatchAt ι X (aut K e ι X) u := by
  let R := (aut K e ι X).locFin u
  have h := aut_artin K e ι ho
  suffices R.Unramified from ⟨this, (weilTrace_artin h).roots_eq this⟩
  obtain ⟨t, ht⟩ := LocCompatible.gal_fin (K := K) e u u.loc rfl
  have he (x y) : R.char (x, y) = ι ((X.loc u).char (LocalWeil.toGalois _ x)) := by
    unfold R
    rw [Param.locFin, Param.char_comp, h, ht, FRep.char_conj]
    rfl
  apply (Param.trivialOn_iff_char ..).mpr
  rintro ⟨x, y⟩ hm
  suffices R.char (x, y) = R.char (1,1) by
    rw [this]; change R.char 1 = _; simp
  rw [he, he, map_one]
  simp [FRep.char, hu _ (gal_inertia hm.1)]


open scoped Classical in
lemma unramified_ind_iff [LocMackey K] (a : MotionArc K e' e) {v : FinPlace E}
    (hv : v.UnramOf a.f.base) :
    ((P.ind a.map).locFin v).Unramified ↔
    ∀ u : FinPlace F, u.restrict a.f.base = v → (P.locFin u).Unramified := by
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  have he : (P.ind a.map).locFin v =
      ∑ w : LocalMaps.FinFiber a.f.base v, (P.locFin w.1).ind (b.mapFin v w) :=
    congrArg (fun R => R.finite v) (P.locFamily_ind a b)
  rw [he, Param.unramified_sum]
  have one (w : LocalMaps.FinFiber a.f.base v) :
      ((P.locFin w.1).ind (b.mapFin v w)).Unramified ↔ (P.locFin w.1).Unramified := by
    by_cases hz : P.locFin w.1 = 0
    · simp [hz]
    refine (Param.unramified_ind _ (b.good_weilFin v w)
      (LocalWeil.compatible_map _ _) hz).trans (and_iff_left ?_)
    rw [LocalMaps.weilFin, LocalWeil.range_map]
    have hr := ((b.finite v w).inertia_le_range (b.cont_fin v w)).mpr (by
      let := a.f.base.toAlgebra
      rw [FinPlace.ramIndex_comp w.2]
      exact hv _ w.2)
    exact fun _ hg => hr (gal_inertia hg)
  exact ⟨fun h u hu => (one ⟨u, hu⟩).mp (h _ (Finset.mem_univ _)),
    fun h w _ => (one w).mpr (h w.1 w.2)⟩

end MatchAt
end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
