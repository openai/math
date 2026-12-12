module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoCoverage
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoRec

/-!
# Algorithm for geometric expressions: generic engine

Given effective constructors on system data `D`, implement completion
and computation of that data on arbitrary `GeoExpr`s.
We will use period data as `D`.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective
open Groups MumfordTate

lemma SysReduction.can {D D' : SysData} (h : SysReduction D D') :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [ERep n] (X : Sys K n),
    nfData K ⟶ₑ finData n ⟶ₑ D K X ⟶ₑ D' K X) := h

lemma SysReduction.refl (D : SysData) : SysReduction D D := by
  unfold SysReduction
  eff

lemma SysReduction.trans {D D' D'' : SysData}
    (h : SysReduction D D') (h' : SysReduction D' D'') : SysReduction D D'' := by
  unfold SysReduction at *
  eff

@[effect] lemma efi_get_finData : Can (INPUT i : EFI, finData i) := by
  eff_intro (i,h)
  eff_apply h eff_stop

@[effect] lemma can_efi_of : Can (
    ALL (α : Type) [DecidableEq α] [Fintype α] [ERep α],
    finData α ⟶ₑ getE (EFI.of α)) := by
  eff_intro _ _ _ _ h
  eff_change finData _
  eff

namespace GeoExpr

/-- Decide p and if true compute t. -/
def attempt (p : Prop) (t : ETask) : ETask :=
  getE p ∧ₑ (ALL _ : p, t)

lemma attempt_pos : Can (ALL (p : Prop) (t : ETask) (_ : p), t ⟶ₑ attempt p t) := by
  eff_intro p t h _
  eff_split
  · eff_true
    exact h
  · eff

lemma attempt_neg : Can (ALL (p : Prop) (t : ETask) (_ : ¬p), attempt p t) := by
  eff_intro p t h
  eff_split
  · eff_false
    exact h
  · eff_intro h'
    eff_abort
    exact h h'

variable {K : IntermediateField ℚ ℂ}

section

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def GoodSub (X : Sys K n) (b : Matrix n m ℚ) : Prop :=
  ∃ Y, Mono Y X b

def GoodQuot (X : Sys K n) (b : Matrix m n ℚ) : Prop :=
  ∃ Y, Epi X Y b

variable [ERep n] [ERep m]

/-- Check if b makes a subobject; construct it and dR matrix if so. -/
def trySub (X : Sys K n) (b : Matrix n m ℚ) : ETask :=
  attempt (GoodSub X b)
    (SOME Y, ensureE (Mono Y X b) (dRMat Y X b))

/-- Check if b makes a quotient; construct it and dR matrix if so. -/
def tryQuot (X : Sys K n) (b : Matrix m n ℚ) : ETask :=
  attempt (GoodQuot X b)
    (SOME Y, ensureE (Epi X Y b) (dRMat X Y b))

end

section

variable {i j : EFI}

lemma sum_valid (e : GeoExpr K i) (f : GeoExpr K j) :
    (e.sum f).Valid ↔ e.Valid ∧ f.Valid := by
  simp only [Valid, Fits]
  exact ⟨fun ⟨_, _, _, h, k, _⟩ => ⟨⟨_,h⟩, _, k⟩,
    fun ⟨⟨_,h⟩, _, k⟩ => ⟨_, _, _, h, k, rfl⟩⟩

lemma tens_valid (e : GeoExpr K i) (f : GeoExpr K j) :
    (e.tens f).Valid ↔ e.Valid ∧ f.Valid := by
  simp only [Valid, Fits]
  exact ⟨fun ⟨_, _, _, h, k, _⟩ => ⟨⟨_,h⟩, _, k⟩,
    fun ⟨⟨_,h⟩, _, k⟩ => ⟨_, _, _, h, k, rfl⟩⟩

lemma dual_valid (e : GeoExpr K i) : e.dual.Valid ↔ e.Valid := by
  simp only [Valid, Fits]
  exact ⟨fun ⟨_, _, h, _⟩ => ⟨_,h⟩, fun ⟨_,h⟩ => ⟨_, _, h, rfl⟩⟩

lemma sub_valid {e : GeoExpr K i} {X : Sys K i} (h : e.Fits X) (b : Matrix i j ℚ) :
    (e.sub b).Valid ↔ GoodSub X b := by
  simp only [Valid, Fits, GoodSub]
  refine ⟨?_, fun ⟨Y,hY⟩ => ⟨Y,X,h,hY⟩⟩
  rintro ⟨Y,Z,hZ,m⟩
  exact ⟨Y, by simpa using (unique e hZ h).comp m.1, m.2⟩

lemma quot_valid {e : GeoExpr K i} {X : Sys K i} (h : e.Fits X) (b : Matrix j i ℚ) :
    (e.quot b).Valid ↔ GoodQuot X b := by
  simp only [Valid, Fits, GoodQuot]
  refine ⟨?_, fun ⟨Y,hY⟩ => ⟨Y,X,h,hY⟩⟩
  rintro ⟨Y,Z,hZ,m⟩
  exact ⟨Y, by simpa using m.1.comp (unique e h hZ), m.2⟩

end

end GeoExpr

open GeoExpr

/-- Effective closure under tensor constructions (subquotients given
with both Betti and de Rham matrix). -/
structure SysTensorEff (D : SysData) : Prop where
  unit : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ D K (RSys.unit _ _))
  sum : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i j : EFI) (X : Sys K i) (Y : Sys K j),
    nfData K ⟶ₑ getE i ⟶ₑ getE j ⟶ₑ D K X ⟶ₑ D K Y ⟶ₑ D K (X.sum Y))
  tens : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i j : EFI) (X : Sys K i) (Y : Sys K j),
    nfData K ⟶ₑ getE i ⟶ₑ getE j ⟶ₑ D K X ⟶ₑ D K Y ⟶ₑ D K (X.tens Y))
  dual : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i : EFI) (X : Sys K i),
    nfData K ⟶ₑ getE i ⟶ₑ D K X ⟶ₑ D K X.dual)
  sub : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i j : EFI) (X : Sys K i) (Y : Sys K j)
    (b : Matrix i j ℚ) (_ : Mono Y X b),
    nfData K ⟶ₑ getE i ⟶ₑ getE j ⟶ₑ D K X ⟶ₑ getE b ⟶ₑ dRMat Y X b ⟶ₑ D K Y)
  quot : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i j : EFI) (X : Sys K i) (Y : Sys K j)
    (b : Matrix j i ℚ) (_ : Epi X Y b),
    nfData K ⟶ₑ getE i ⟶ₑ getE j ⟶ₑ D K X ⟶ₑ getE b ⟶ₑ dRMat X Y b ⟶ₑ D K Y)

/-- Further ability to test and complete. -/
structure SysSubEff (D : SysData) : Prop where
  sub : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i j : EFI) (X : Sys K i)
    (b : Matrix i j ℚ),
    nfData K ⟶ₑ getE i ⟶ₑ getE j ⟶ₑ D K X ⟶ₑ getE b ⟶ₑ trySub X b)
  quot : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i j : EFI) (X : Sys K i)
    (b : Matrix j i ℚ),
    nfData K ⟶ₑ getE i ⟶ₑ getE j ⟶ₑ D K X ⟶ₑ getE b ⟶ₑ tryQuot X b)

namespace GeoExpr

lemma derive {seed D : SysData} (h : SysTensorEff D)
    (hseed : SysReduction seed D) :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      nfData K ⟶ₑ
      ALL (i : EFI) (e : GeoExpr K i),
        e.input seed ⟶ₑ
        ALL X, e.frames X ⟶ₑ D K X) := by
  eff_intro K _ _
  eff_apply can_process K seed
    (fun _ e => ALL X, e.frames X ⟶ₑ D K X)
  · eff_intro i X _ _ Y fr
    rw [frames] at fr
    eff_obtain r := fr
    subst Y
    eff_apply hseed.can
    all_goals eff
  · eff_intro Y fr
    rw [frames] at fr
    eff_obtain r := fr
    subst Y
    eff_apply h.unit
    eff
  · eff_intro i j f g _ _ _ _ X fr
    rw [frames] at fr
    eff_obtain Y Z hyz := fr
    rcases hyz with ⟨_, _, rfl⟩
    eff_apply h.sum K i j
    all_goals eff
  · eff_intro i j f g _ _ _ _ X fr
    rw [frames] at fr
    eff_obtain Y Z hyz := fr
    rcases hyz with ⟨_, _, rfl⟩
    eff_apply h.tens K i j
    all_goals eff
  · eff_intro i f _ _ X fr
    rw [frames] at fr
    eff_obtain Y hy := fr
    rcases hy with ⟨_, rfl⟩
    eff_apply h.dual K i
    all_goals eff
  · eff_intro i j f b _ _ _ _ X fr
    rw [frames] at fr
    eff_obtain Y hy := fr
    eff_apply h.sub K i j Y X b hy.2
    all_goals eff
  · eff_intro i j f b _ _ _ _ X fr
    rw [frames] at fr
    eff_obtain Y hy := fr
    eff_apply h.quot K i j Y X b hy.2
    all_goals eff

lemma reduction {seed D : SysData} (h : SysTensorEff D)
    (hseed : SysReduction seed D) : SysReduction (made seed) D := by
  unfold SysReduction
  eff_intro K _ n _ _ _ X _ _ m
  eff_obtain e := m
  eff_apply (derive h hseed) K _ e X
  all_goals eff

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- Completion with extra data. -/
def run (D : SysData) {i : EFI} (e : GeoExpr K i) : ETask :=
  attempt e.Valid
    (SOME X, ensureE (e.Fits X) (e.frames X ∧ₑ D K X))

lemma can_run {seed D : SysData} (h : SysTensorEff D) (s : SysSubEff D)
    (hseed : SysReduction seed D) : Can (
    ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      nfData K ⟶ₑ
      ALL (i : EFI) (e : GeoExpr K i), e.input seed ⟶ₑ run D e) := by
  eff_intro K _ _
  eff_apply can_process K seed (fun _ e => run D e)
  · eff_intro i X _ _
    have hf : (GeoExpr.leaf X (i := i)).Fits X := by rw [Fits]
    unfold run
    eff_apply attempt_pos
    · exact ⟨_,hf⟩
    eff_use X
    eff_split
    · eff_split
      · rw [frames]
        eff_split
        · eff
        · rfl
      · eff_apply hseed.can <;> eff
    · exact hf
  · have hf : GeoExpr.unit.Fits (RSys.unit K _) := by rw [Fits]
    unfold run
    eff_apply attempt_pos
    · exact ⟨_,hf⟩
    eff_use RSys.unit _ _
    eff_split
    · eff_split
      · rw [frames]
        eff_split
        · eff
        · rfl
      · eff_apply h.unit
        eff
    · exact hf
  · eff_intro i j f g _ _ u v
    eff_split
    · rw [sum_valid]
      eff
    · eff_intro hv
      rw [sum_valid] at hv
      eff_obtain X hx := u eff_snd hv.1
      eff_obtain Y hy := v eff_snd hv.2
      eff_use X.sum Y
      eff_split
      · eff_split
        · rw [frames]
          eff_use X
          eff_use Y
          eff_split
          · eff
          · exact ⟨hx,hy,rfl⟩
        · eff_apply h.sum K i j <;> eff
      · exact ⟨_,_,hx,hy,rfl⟩
  · eff_intro i j f g _ _ u v
    eff_split
    · rw [tens_valid]
      eff
    · eff_intro hv
      rw [tens_valid] at hv
      eff_obtain X hx := u eff_snd hv.1
      eff_obtain Y hy := v eff_snd hv.2
      eff_use X.tens Y
      eff_split
      · eff_split
        · rw [frames]
          eff_use X
          eff_use Y
          eff_split
          · eff
          · exact ⟨hx,hy,rfl⟩
        · eff_apply h.tens K i j <;> eff
      · exact ⟨_,_,hx,hy,rfl⟩
  · eff_intro i f _ u
    eff_split
    · rw [dual_valid]
      eff
    · eff_intro hv
      rw [dual_valid] at hv
      eff_obtain X hx := u eff_snd hv
      eff_use X.dual
      eff_split
      · eff_split
        · rw [frames]
          eff_use X
          eff_split
          · eff
          · exact ⟨hx,rfl⟩
        · eff_apply h.dual K i <;> eff
      · exact ⟨_,hx,rfl⟩
  · eff_intro i j f b _ _ u _
    eff_cases hv : f.Valid
    · eff
    · eff_obtain X hx := u eff_snd hv
      eff_have v : trySub X b
      · eff_apply s.sub K i j <;> eff
      unfold run
      rw [sub_valid hx]
      eff_split
      · eff
      · eff_intro hg
        eff_obtain Y hy := v eff_snd hg
        eff_use Y
        eff_split
        · eff_split
          · rw [frames]
            eff_use X
            eff_split
            · eff
            · exact ⟨hx,hy⟩
          · eff_apply h.sub K i j X Y b hy <;> eff
        · exact ⟨X,hx,hy⟩
    · unfold run
      eff_apply attempt_neg
      rintro ⟨_, X, hx, _⟩
      exact hv ⟨X,hx⟩
  · eff_intro i j f b _ _ u _
    eff_cases hv : f.Valid
    · eff
    · eff_obtain X hx := u eff_snd hv
      eff_have v : tryQuot X b
      · eff_apply s.quot K i j <;> eff
      unfold run
      rw [quot_valid hx]
      eff_split
      · eff
      · eff_intro hg
        eff_obtain Y hy := v eff_snd hg
        eff_use Y
        eff_split
        · eff_split
          · rw [frames]
            eff_use X
            eff_split
            · eff
            · exact ⟨hx,hy⟩
          · eff_apply h.quot K i j X Y b hy <;> eff
        · exact ⟨X,hx,hy⟩
    · unfold run
      eff_apply attempt_neg
      rintro ⟨_, X, hx, _⟩
      exact hv ⟨X,hx⟩

end GeoExpr

theorem geo_algorithm_of_data {geo : GeoPred} {seed D : SysData}
    (h : SysTensorEff D) (s : SysSubEff D)
    (hseed : SysReduction seed D) (ha : SysReduction D geoAnswers)
    (hgeo : ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
      geo K = (admitsData seed K).Generate)
    (hk : ∀ (K : IntermediateField ℚ ℂ) [NumberField K], ∀ x : K, Eff x) :
    GeoAlgorithm geo seed where
  completion := by
    eff_intro K _ i e _ _
    eff_have u : e.run D
    · eff_apply (can_run h s hseed) <;> eff
    eff_split
    · eff
    · eff_intro hv
      eff_obtain X hx := u eff_snd hv
      eff_use X
      eff_split
      · eff
      · exact hx
  answers := (reduction h hseed).trans ha
  coverage := by
    intro K _ n _ _ _ X hn
    rw [hgeo]
    exact can_made_iff_generate (hk K) hn
  unique e _ _ hx hy := unique e hx hy
  frames e X hx := can_frames_iff (hk _) e X hx

end OAI.NumberTheory.Transcendence.Effective
