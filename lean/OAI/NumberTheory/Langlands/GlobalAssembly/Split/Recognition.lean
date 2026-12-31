module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Split
public import OAI.NumberTheory.Langlands.GlobalAssembly.Unique

/-!
# Recognition as the split atlas model
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open CFT WeilAtlas

variable {F E : GObj} {K L : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Group L] [TopologicalSpace L] [GalCompact L] {X : ClassFamily K} {Y : ClassFamily L}

variable [GlobalFormation] {T : Root}

/-- Once a split atlas model is known to satisfy Tate's axioms,
every Tate model is again a split atlas model. -/
theorem Split.transfer (S : Split T L) (h : IsTate S.family) (t : IsTate X) :
    ∃ U : Split T K, X = U.family := by
  obtain ⟨p,homeo,e⟩ := unique t h
  have tp (x) : (p.hom x).1 = x.1 := by
    obtain ⟨x,rfl⟩ := (over_iff ..).mp ((ledger X).base_mem x)
    have c := congrArg (IdeleClass.time _) (e _ _ x)
    rw [h.time_cl,t.time_cl] at c
    change (p.hom (ZF.subtype K _ _)).1 = _
    rw [← p.subtype_homF]
    exact c
  have section_p (r) : p.hom (r,1) = (r,1) := by
    rw [← div_eq_one]
    apply h.separates
    intro M _ _ _ i
    refine ⟨p.homF i (r,1) / (r,1), ?_, ?_⟩
    · rw [map_div,p.subtype_homF]
      rfl
    rw [map_div,e,h.cl_time,t.cl_time,div_self']
  let U : Split T K := {
    toLight := S.toLight
    incl := S.incl.comp p.hom
    emb := S.emb.comp homeo.isClosedEmbedding
    onto := S.onto.comp homeo.surjective
    gamma x := (S.gamma _).trans (p.gal x)
    time x := (S.time _).trans (tp x)
    section_time r := by
      change S.incl (p.hom _) = _
      rw [section_p]
      exact S.section_time r }
  refine ⟨U,?_⟩
  suffices he : @X.cl = @U.family.cl by exact congrArg ClassFamily.mk he
  funext M _ _ i
  have st : (S.pin i).Strict (U.pin i) (.id _) (p.homF i).toMonoidHom :=
    ⟨Arrow.id_comp _,fun x => congrArg S.incl (p.subtype_homF _ x)⟩
  have self : (U.pin i).Strict (U.pin i) (.id _) (.id _) := ⟨Arrow.id_comp _,fun _ => rfl⟩
  ext x
  rw [← e]
  exact (st.cl_norm x).trans (self.cl_norm x).symm

end OAI.NumberTheory.Langlands.GlobalAssembly
