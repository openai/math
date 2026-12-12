module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
public import OAI.NumberTheory.Transcendence.Groups.RSys.Sub

/-!
# Subobjects of mixed Hodge structures

They are characterized by rationality and stability by the torus action.
We construct induced structures for subspaces and quotient spaces. A system
compatible with MHS stays so after taking subquotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Function DirectSum

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {f : Matrix m n ℂ}

lemma matStable_of_graded {T : HT → GL n ℂ} {S} (h : GradedSub (hodgeSpace T) S) (t) :
    MatStable (T t).val S := by
  apply matStable_iff_le_comap.mpr
  refine h.trans (iSup_le fun i x hx => ?_)
  rw [Submodule.mem_comap, mulVecLin_apply, mem_hodgeSpace.mp hx.2]
  exact S.smul_mem _ hx.1


lemma Exhausts.graded_iff {T : HT → GL n ℂ} (h : Exhausts T) (S) :
    GradedSub (hodgeSpace T) S ↔ ∀ t, MatStable (T t).val S := by
  refine ⟨matStable_of_graded, fun hs => ?_⟩
  generalize he : Module.finrank ℂ S = d
  obtain ⟨g, hi, rfl⟩ := exists_minj_range S (he.trans (Fintype.card_fin _).symm)
  choose A hA using fun t => (hs t).lift_gl hi
  apply (h.of_injective hA hi).isInternal.gradedSub_range
  intro i
  simpa only [hodgeRegion_singleton] using map_hodgeRegion_le hA {i}

lemma Exhausts.line {T : HT → GL n ℂ} (h : Exhausts T) {v}
    (hs : ∀ t, (T t).val *ᵥ v ∈ ℂ ∙ v) :
    ∃ i, v ∈ hodgeSpace T i := by
  have hg := (h.graded_iff _).mpr fun t => matStable_span_singleton_iff.mpr (hs t)
  by_contra! hv
  have hz : ℂ ∙ v ≤ ⊥ := hg.trans (iSup_le fun i =>
    (Submodule.disjoint_span_singleton.mpr fun h' => (hv i h').elim).symm.le_bot)
  exact hv 0 ((hz.trans bot_le) (Submodule.mem_span_singleton_self _))

namespace MHS

variable {M : MHS n} {N : MHS m} {S : Submodule ℂ (n → ℂ)}


lemma fst_eq_snd_of_real {i v} (hv : v ∈ M.piece i) (hr : star v = v) (hne : v ≠ 0) :
    i.1 = i.2 := by
  obtain ⟨q, p⟩ := i
  have hv' := M.conjSub_piece_le p q ((mem_conjSub _ v).mpr (by rwa [hr]))
  rw [← part_eq M.piece (p,q), part_sup] at hv'
  by_contra hpq
  have hz := M.internal.mem_part.mp hv' (q,p) (by simp only [Prod.mk.injEq]; omega)
  exact hne ((M.internal.proj_same hv).symm.trans hz)

lemma line_real {v} (hr : star v = v)
    (hs : ∀ t, (M.action t).val *ᵥ v ∈ ℂ ∙ v) :
    ∃ a, v ∈ M.piece (a,a) := by
  rcases eq_or_ne v 0 with rfl|hne
  · exact ⟨0, zero_mem _⟩
  obtain ⟨⟨a,b⟩, hv⟩ := M.exhausts.line hs
  rw [M.hodgeSpace_eq] at hv
  obtain rfl : a = b := fst_eq_snd_of_real hv hr hne
  exact ⟨a, hv⟩

lemma graded_iff :
    GradedSub M.piece S ↔ ∀ t, MatStable (M.action t).val S := by
  rw [← M.hodgeSpace_eq]
  exact M.exhausts.graded_iff _

lemma IsSub.tripleGraded (h : M.IsSub S) :
    TripleGraded M.W M.F (fun q => conjSub (M.F q)) S :=
  (M.opposed.subtype_iff S).mp h.opposed

lemma IsSub.graded (h : M.IsSub S) : GradedSub M.piece S :=
  h.tripleGraded.graded


lemma IsSub.stable (h : M.IsSub S) (t) : MatStable (M.action t).val S :=
  graded_iff.mp h.graded t

lemma isSub_iff_graded :
    M.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ GradedSub M.piece S := by
  refine ⟨fun h => ⟨h.defined, h.graded⟩, fun ⟨hr, hg⟩ =>
    ⟨hr, (M.opposed.subtype_iff S).mpr ⟨hg, ?_⟩⟩⟩
  simpa only [hr.conjSub_eq, M.conjSub_piece] using gradedSub_orderIso conjSub hg

theorem isSub_iff :
    M.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ ∀ t, MatStable (M.action t).val S := by
  rw [isSub_iff_graded, graded_iff]

lemma isSub_W (M : MHS n) (w : ℤ) : M.IsSub (M.W w) :=
  isSub_iff_graded.mpr ⟨M.defined_W w, (M.opposed.tripleGraded_W w).graded⟩

lemma IsHom.range (hf : M.IsHom N f) : N.IsSub f.mulVecLin.range :=
  isSub_iff.mpr ⟨hf.rat.definedOver_range, fun t => matStable_range (hf.comm t)⟩

lemma IsHom.ker (hf : M.IsHom N f) : M.IsSub f.mulVecLin.ker :=
  isSub_iff.mpr ⟨hf.rat.definedOver_ker, fun t => matStable_ker (hf.comm t)⟩


/-- Induced structure for a subobject. -/
@[simps]
def comap (N : MHS m) (hf : IsRationalPoint ℚ f) (hi : Injective f.mulVec)
    (hr : N.IsSub f.mulVecLin.range) : MHS n where
  W w := (N.W w).comap f.mulVecLin
  F p := (N.F p).comap f.mulVecLin
  defined_W w := (N.defined_W w).mat_comap hf
  opposed := by
    simp only [hf.conjSub_comap]
    exact N.opposed.comap hi hr.tripleGraded

lemma comap_isHom (hf hi hr) : (N.comap (f := f) hf hi hr).IsHom N f :=
  ⟨hf, fun _ => Submodule.map_le_iff_le_comap.mpr le_rfl,
    fun _ => Submodule.map_le_iff_le_comap.mpr le_rfl⟩

/-- Induced structure for a quotient. -/
@[simps]
def map (M : MHS n) (hf : IsRationalPoint ℚ f) (hs : Surjective f.mulVec)
    (hk : M.IsSub f.mulVecLin.ker) : MHS m where
  W w := (M.W w).map f.mulVecLin
  F p := (M.F p).map f.mulVecLin
  defined_W w := (M.defined_W w).mat_map hf
  opposed := by
    simp only [hf.conjSub_map]
    exact M.opposed.map hs hk.tripleGraded

lemma map_isHom (hf hs hk) : M.IsHom (M.map (f := f) hf hs hk) f :=
  ⟨hf, fun _ => le_rfl, fun _ => le_rfl⟩


end MHS

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*} {h : HT → I}
variable {X : RSys K I n} {Y : RSys K I m} {M : MHS n} {N : MHS m}

lemma IsMHS.T_line (hX : X.IsMHS h) {v} (hv : IsRationalPoint ℚ v)
    (hs : ∀ z, (X.T (h z)).val *ᵥ v ∈ ℂ ∙ v) :
    ∃ a, v ∈ X.hodgePiece h (a,a) := by
  rw [← hX.mhs_piece]
  apply MHS.line_real (hv Complex.conjAe.toRingEquiv (.rat _))
  simpa only [hX.mhs_action]

lemma IsSub.toMHS {S} (hs : X.IsSub S) (hX : X.HasMHS h M) : M.IsSub S :=
  MHS.isSub_iff.mpr ⟨hs.defined, fun _ => by rw [← hX.act]; exact hs.stable _⟩

lemma HasMHS.of_mono (hY : Y.HasMHS h N)
    (hf : X.IsHom Y f) (hm : M.IsHom N f) (hi : Injective f.mulVec) :
    X.HasMHS h M where
  act t := by
    apply Units.ext
    apply mat_cancel_left hi
    rw [hf.comm, hm.comm, hY.act]
  defined p := by
    rw [← hm.triple.strictF_inj M.opposed N.opposed hi, X.dRSub_comap Y]
    exact (hY.defined _).mat_comap hf.rat_dR


lemma HasMHS.of_epi (hX : X.HasMHS h M)
    (hf : X.IsHom Y f) (hm : M.IsHom N f) (hs : Surjective f.mulVec) :
    Y.HasMHS h N where
  act t := by
    apply Units.ext
    apply mat_cancel_right hs
    rw [← hf.comm, ← hm.comm, hX.act]
  defined p := by
    rw [← hm.triple.strictF_surj M.opposed N.opposed hs, X.dRSub_map Y]
    exact (hX.defined _).mat_map hf.rat_dR

lemma IsMHS.of_mono (hY : Y.IsMHS h) (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.IsMHS h := by
  obtain ⟨N, hY⟩ := hY
  exact (hY.of_mono hf (MHS.comap_isHom hf.rat hi (hf.range.toMHS hY)) hi).isMHS

lemma IsMHS.of_epi (hX : X.IsMHS h) (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.IsMHS h := by
  obtain ⟨M, hX⟩ := hX
  exact (hX.of_epi hf (MHS.map_isHom hf.rat hs (hf.ker.toMHS hX)) hs).isMHS

theorem IsMHS.subquotient (hY : Y.IsMHS h) (hq : X.Subquotient Y) : X.IsMHS h := by
  obtain ⟨k, Z, i, p, hi, hi', hp, hp'⟩ := hq
  exact (hY.of_mono hi hi').of_epi hp hp'

end RSys
end OAI.NumberTheory.Transcendence.Groups
