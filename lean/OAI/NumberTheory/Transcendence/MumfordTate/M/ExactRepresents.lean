module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactTarget

/-!
# Represented system of a strong setup
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Setup

open Groups Deep Matrix

local notation "s" => algebraMap ℚ ℂ
variable {S : Setup} {pp : PP}

public lemma Strong.stable (h : S.Strong) : S.Stable := by
  obtain ⟨_,w⟩ := h
  exact w.stable

public lemma Represents.geometric {X : Sys ⊥ S.T} (h : S.Represents pp X) :
    Geometric pp ⊥ X := by
  obtain ⟨r,_,Y,hY,hX⟩ := h
  rw [← RSys.dual_dual X]
  refine (sysRule pp ⊥).closed.dual
    ((sysRule pp ⊥).closed.subquotient ((sysRule pp ⊥).geometric_rat r) ?_)
  exact (RSys.Subquotient.of_mono hX minj_matInr).trans (.of_epi hY msurj_matSnd)

lemma Strong.flagSys (h : S.Strong) :
    ∃ U : GSys s (S.F ⊕ S.T), S.universal.IsHom U (matSnd _ _ _) ∧
      S.univ.dual.IsHom U (matInr _ _ _) := by
  refine ⟨⟨1,fun i => (h.stable i).flag.quot⟩, (RSys.isHom_top_iff ..).mpr
    ⟨fun σ _ => map_matSnd (σ : ℂ →+* ℂ), fun i => ?_⟩,
    (RSys.isHom_top_iff ..).mpr ⟨fun σ _ => map_matInr (σ : ℂ →+* ℂ), fun i => ?_⟩⟩
  · refine Matrix.ext_of_mulVec_single fun _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, matSnd_mulVec, matSnd_mulVec]
    exact (h.stable i).flag.readVec_mulVec _
  · refine Matrix.ext_of_mulVec_single fun _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, matInr_mulVec, matInr_mulVec,
      RSys.dual_T, ← h.stable.tblock_eq]
    exact (mulVec_elim_right_of_zero (h.stable i).flag.t _).symm

variable [Cell.Frames.Existence]

lemma Strong.reads_anchor (nat : (sysRule pp ⊥).Natural)
    {r : (S.atPt S.a).Frames s S.r S.indices} (hb : r.b = S.b) :
    RSys.Reads ((sysRule pp ⊥).reader s) S.universal (r.sys pp ⊥) := by
  rw [universal, ← hb]
  exact nat.reads .rat r

public lemma Strong.represents_iff (h : S.Strong) (nat : (sysRule pp ⊥).Natural)
    (X : Sys ⊥ S.T) :
    S.Represents pp X ↔ RSys.Reads ((sysRule pp ⊥).reader s) S.univ X := by
  obtain ⟨U,hs,hi⟩ := h.flagSys
  constructor
  · rintro ⟨r,hb,Y,hY,hX⟩
    simpa only [RSys.dual_dual] using
      (((Strong.reads_anchor nat hb).of_epi hs hY msurj_matSnd).of_mono hi hX minj_matInr).dual
  · intro hX
    let r : (S.atPt S.a).Frames s S.r S.indices := .ofB S.b
    obtain ⟨Y,hU,hY⟩ := (Strong.reads_anchor (r := r) nat rfl).epi hs msurj_matSnd
    exact ⟨r,rfl,Y,hY,hi.of_reads hX.dual hU⟩

public theorem Strong.exists_represents (h : S.Strong) (nat : (sysRule pp ⊥).Natural) :
    ∃ X : Sys ⊥ S.T,
      Geometric pp ⊥ X ∧ RSys.Reads ((sysRule pp ⊥).reader s) S.univ X ∧ S.Represents pp X := by
  obtain ⟨U,hs,hi⟩ := h.flagSys
  let r : (S.atPt S.a).Frames s S.r S.indices := .ofB S.b
  obtain ⟨Y,hU,hY⟩ := (Strong.reads_anchor (r := r) nat rfl).epi hs msurj_matSnd
  obtain ⟨Z,_,hZ⟩ := hU.mono hi minj_matInr
  have hp : S.Represents pp Z.dual :=
    ⟨r,rfl,Y,hY,by rwa [RSys.dual_dual]⟩
  exact ⟨Z.dual, hp.geometric, (h.represents_iff nat _).mp hp, hp⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Setup
