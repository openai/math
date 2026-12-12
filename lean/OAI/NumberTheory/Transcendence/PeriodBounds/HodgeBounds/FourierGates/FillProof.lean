module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Fill
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Frame

/-!
# Reading an innovation call (proof)

Everything is in the lattice. After adding the independent future, a map
supported in this window points into the whole state iff its restriction
points into the innovation. Then use defect duality to compute the gain.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lat

open ShiftedLattice

variable [Sound] {ι : Type} {W : Env ι} {d : Bulk ι} {X Y : Frame ι}

lemma gain_congr {Z : Frame ι}
    (x : Lat W d X) (y : Lat W d Y) (z : Lat W d Z) (M : Mats Y X) (N : Mats Z X)
    (h : ∀ t : Lat W d X, t.Arrow y M ↔ t.Arrow z N) :
    vol (x.merge y M) - vol y = vol (x.merge z N) - vol z := by
  have hg : x.guardAlong y M = x.guardAlong z N :=
    eq_of_forall_le_iff fun t ↦ by rw [le_guardAlong, le_guardAlong, h]
  rw [sub_eq_sub_iff_add_eq_add (c := vol x) (d := vol (x.guardAlong y M)) |>.mpr
    (defect x y M), hg]
  exact (sub_eq_sub_iff_add_eq_add.mpr (defect x z N)).symm

lemma pull_merge_via (x : Lat W d X) (y : Lat W d Y)
    (Z : Frame ι) (N : Mats Z X) (S : Mats Y Z) (h : ∀ i, Inj (S i)) :
    (x.merge y (fun i ↦ S i * N i)).pull Z S h =
      x.merge (y.pull Z S h) N := by
  obtain ⟨u,v⟩ := merge_le.mp (le_refl (x.merge y (fun i ↦ S i * N i)))
  have w := pull_mono v Z S h
  refine (eq_of_le_of_vol (merge_le.mpr ⟨arrow_pull.mpr u,w⟩) ?_).symm
  rw [← sub_le_sub_iff_right (vol (y.pull Z S h)),
    ← gain_congr x y (y.pull Z S h) _ _ (fun _ ↦ arrow_pull.symm)]
  simpa only [gap, sup_eq_left.mpr w, sup_eq_left.mpr v] using
    gap_pull (x.merge y (fun i ↦ S i * N i)) y Z S h

lemma push_merge_kill (x : Lat W d X) (y : Lat W d Y)
    (M : Mats Y X) (Z : Frame ι) (N : Mats Z Y)
    (k : ∀ i, Surj (N i)) (h : ∀ i, N i * M i = 0) :
    (x.merge y M).push Z N k = y.push Z N k :=
  eq_of_forall_ge_iff fun _ => by
    rw [push_le,merge_arrow,push_le, and_iff_right_iff_imp]
    intro
    simp only [h]
    exact arrow_zero ..

/-- `S`: tail inclusion, `T`: window readout, `Q`: window inclusion,
`F`: through the future into the tail, `M`: window from full. -/
lemma gain_window {Z : Frame ι} (A G D : Lat W d X) (h : A ≤ G)
    (S : Mats X Y) (T : Mats Z Y) (Q : Mats Y Z) (F : Mats Y X) (M : Mats Z X)
    (hs : ∀ i, Inj (S i)) (ht : ∀ i, Surj (T i)) (hm : ∀ i, Surj (M i))
    (tf : ∀ i, T i * F i = 0) (tq : ∀ i, T i * Q i = 1)
    (qt : ∀ i, Q i * T i = 1 - F i * S i) :
    let B := G.merge A (fun i ↦ S i * F i)
    vol (D.merge B (fun i ↦ S i * (Q i * M i))) - vol B =
      gap (D.push Z M hm) ((A.pull Y S hs).push Z T ht) := by
  intro B
  let x := A.pull Y S hs
  let z := x.push Z T ht
  rw [gap, ← merge_eq_sup D z M hm]
  apply gain_congr
  intro t
  unfold B
  rw [← arrow_pull (M := fun i ↦ Q i * M i) (hn := hs), pull_merge_via]
  constructor
  · intro e
    have v : (G.merge x F).Arrow z T :=
      push_le.mp (push_merge_kill _ _ _ _ _ ht tf).le
    simpa only [← Matrix.mul_assoc, tq, Matrix.one_mul] using v.comp e
  intro e
  suffices v : z.Arrow (G.merge x F) Q from v.comp e
  obtain ⟨u,b⟩ := merge_le.mp (le_refl (G.merge x F))
  have l : x.Arrow G S := (A.pull_arrow ..).post h
  exact push_arrow.mpr (((x.arrow_one.post b).add (u.comp l).neg).congr
    (.of_forall fun i ↦ (sub_eq_add_neg ..).symm.trans (qt i).symm))

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lat

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Window ShiftedLattice Circuit Matrix Classical
open scoped Kronecker

private def projSet {I : Type} [DecidableEq I] (s : Set I) : Matrix I I ℂ :=
  diagonal (fun i ↦ if i ∈ s then 1 else 0)

private lemma projSet_range {I J : Type} [DecidableEq I] [Fintype J]
    (f : J → I) (hf : Function.Injective f) :
    projSet (Set.range f) = (rd f)ᴴ * rd f := by
  ext i k
  rw [projSet, diagonal_apply, mul_apply]
  simp only [rd_adjoint_apply, ite_mul, one_mul, zero_mul, rd_apply]
  by_cases h : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    simp [hf.eq_iff]
  · have ht (t) : f t ≠ i := fun e ↦ h ⟨_,e⟩
    simp [h,ht]

variable {P : ℕ}
section Modes
variable (p : Fin P) (n : ℕ)

private lemma now_eq :
    projSet (present p n) =
      cut p n * ((see p n)ᴴ * rd (port p n)) := by
  rw [present, projSet_range _ (port_inj ..), ← Matrix.mul_assoc, ← see_cut,
    conjTranspose_mul, conjTranspose_conjTranspose]

private def fMat := (cut p n)ᴴ - (see p n)ᴴ * rd (port p n)

private lemma fMat_tf : see p n * fMat p n = 0 := by
  rw [fMat, Matrix.mul_sub, see_cut, ← Matrix.mul_assoc, see_epi, Matrix.one_mul, sub_self]

private lemma fMat_fs : (see p n)ᴴ * see p n = 1 - fMat p n * cut p n := by
  rw [fMat, Matrix.sub_mul, cut_iso, ← see_cut]
  simp [Matrix.mul_assoc, cut_iso]

private lemma later_eq :
    projSet (later p n) = cut p n * fMat p n := by
  have h : projSet (later p n) =
      projSet (Set.range (seat p n)) - projSet (present p n) := by
    have hs : present p n ⊆ Set.range (seat p n) := by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩
    ext i j
    simp only [projSet, diagonal_apply, Matrix.sub_apply, later, Set.mem_sdiff]
    by_cases hp : i ∈ present p n
    · rw [ite_eq_left (hs hp)]; simp [hp]
    simp [hp]
  rw [h, fMat, Matrix.mul_sub, ← now_eq, projSet_range _ (seat_inj ..),
    cut, conjTranspose_conjTranspose]

private lemma modeFacts (X : Type) [Fintype X] [DecidableEq X] :
    let I : Matrix X X ℂ := 1
    let S := cut p n ⊗ₖ I
    let T := see p n ⊗ₖ I
    let Q := (see p n)ᴴ ⊗ₖ I
    let F := fMat p n ⊗ₖ I
    let M := rd (port p n) ⊗ₖ I
    projSet (later p n) ⊗ₖ I = S * F ∧ projSet (present p n) ⊗ₖ I = S * (Q * M) ∧
    T * F = 0 ∧ T * Q = 1 ∧ Q * T = 1 - F * S := by
  simp [later_eq, now_eq, ← mul_kronecker_mul, see_epi, fMat_tf, fMat_fs]
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases h : x = y <;> simp [kroneckerMap_apply, one_apply, h]
end Modes

variable {ι : Type} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

private lemma mask_kron (s : ∀ i, Set (Fin (P * m i))) (X : Reg ι) (i : ι) :
    maskModes s X i = projSet (s i) ⊗ₖ (1 : Matrix (X i) (X i) ℂ) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases h : x = y <;>
    simp [maskModes, projSet, kroneckerMap_apply, diagonal_apply, one_apply, h]

theorem fill_joint [Sound] [HasCellAction] [HasInterchange]
    {W : Env ι} {X : ThermalReg W.thermalScale}
    (p : Fin P) (A G : Cell W (beltP P m ◇ X)) (h : A ≤ G)
    (D : Cell W X) (v : ℝ) :
    let U := fill p A G
    let Uv := fillMore p A G (shift (copies (belt P m) D) v)
    let I := scan p A
    let R := copies (rack m) D
    let b := (scan_peer P m X).back
    latRun p U = I.plate b ∧
    latRun p Uv = I.plate b ⊔ (shift R v).plate b ∧
    vol Uv - vol U = liftH (call I R (-v) / P) := by
  dsimp only
  let B : ThermalReg W.thermalScale := beltP P m ◇ X
  let Z : ThermalReg W.thermalScale := rackP m ◇ X
  let Y : ThermalReg W.thermalScale := aisleP p m ◇ X
  let S := blot p m X.toFrame
  let T := Window.read p m X.toFrame
  let Q : Mats Y.toFrame Z.toFrame := fun i ↦ (see p (m i))ᴴ ⊗ₖ (1 : Matrix (X i) _ ℂ)
  let F : Mats Y.toFrame B.toFrame := fun i ↦ fMat p (m i) ⊗ₖ (1 : Matrix (X i) _ ℂ)
  let M : Mats Z.toFrame B.toFrame := fun i ↦ rd (port p (m i)) ⊗ₖ (1 : Matrix (X i) _ ℂ)
  have hf : BoundedSurj W.thermalScale (belt P m) (rack m) (fun i ↦ rd (port p (m i))) 0 :=
    .orth (belt_peer ..) fun _ ↦ rd_epi _ (port_inj ..)
  have hm : Pushes (shift (copies (belt P m) D) v) (shift (copies (rack m) D) v) M :=
    ((BoundedSurj.pushes_origin (X := beltP P m) (Y := rackP m) hf).pack_left D).shift _
  have s : maskModes (fun i ↦ later p (m i)) X.toReg = (fun i ↦ S i * F i) := by
    funext i
    exact (mask_kron _ _ _).trans (modeFacts p (m i) (X i)).1
  have t : maskModes (fun i ↦ present p (m i)) X.toReg =
      (fun i ↦ S i * (Q i * M i)) := by
    funext i
    exact (mask_kron _ _ _).trans (modeFacts p (m i) (X i)).2.1
  have tf (i) : T i * F i = 0 := (modeFacts p (m i) (X i)).2.2.1
  have tq (i) : T i * Q i = 1 := (modeFacts p (m i) (X i)).2.2.2.1
  have qt (i) : Q i * T i = 1 - F i * S i := (modeFacts p (m i) (X i)).2.2.2.2
  have hp := hm.plate (scan_peer P m X).back
  rw [Cell.plate_self] at hp
  have e : latRun p (fill p A G) = (scan p A).plate (scan_peer P m X).back := by
    rw [scan_scale, fill, s, latRun, latTail, Lat.pull_merge_via]
    exact Lat.push_merge_kill _ _ _ _ _ _ tf
  refine ⟨e,?_,?_⟩
  · rw [← e, ← hp, fillMore, t]
    apply eq_of_forall_ge_iff
    intro z
    unfold latRun latTail
    rw [Lat.pull_merge_via, Lat.push_le, Lat.merge_arrow, sup_le_iff, Lat.push_le,
      Lat.push_le, and_comm]
    have r : (fun i => T i * (Q i * M i)) = M := by
      funext i
      rw [← Matrix.mul_assoc,tq,Matrix.one_mul]
    rw [r]
  unfold fillMore fill
  rw [s,t]
  refine (Lat.gain_window A.val G.val _ h S T Q F M (scanTail_pulls p A).inj
    (scan_pushes p A).surj hm.surj tf tq qt).trans ?_
  rw [hp]
  change gap _ (latRun p A.val) = _
  rw [← scan_scale, Cell.gap_plate, call_eq_gap, neg_neg, div_eq_mul_inv]
  have peer := scan_peer P m X
  have hr : W.ratio Z.bulk B.bulk = (P : ℝ)⁻¹ :=
    tendsto_nhds_unique peer.symm.limit (by
      have l := peer.limit.inv₀ peer.ratio_pos.ne'
      rw [scan_ratio P m X] at l
      simpa only [inv_div] using l)
  rw [hr]

theorem filling [Sound] [HasCellAction] [HasInterchange] : Filling := by
  intro ι W P _ m _ X p A G h D v
  exact (fill_joint p A G h D v).2.2

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
