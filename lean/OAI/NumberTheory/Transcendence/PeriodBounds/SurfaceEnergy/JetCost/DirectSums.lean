module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.LossBounds

/-!
# Raw finite direct sums

Laws of `Splice`, finite orthogonal block decomposition of a state.

For existence we replace one block at a time, via spill (going up) and crop
(going down), and the volume formula is part of the induction. An induction
principle in this style will be useful for analytic properties and tracing
presentations.

Also, amplification laws for leaks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology

open Matrix
open scoped Kronecker

variable {ι : Type} {J : Type} [Fintype J]

section

variable {w : ThermalScale ι} {Y : ThermalReg w} {X : J → ThermalReg w} {m : ∀ j, PMat Y (X j)}

lemma Cleave.fare (h : Cleave Y X m) (j : J) : Fare w (m j) 0 := .isometry (h.iso j)

lemma Cleave.easy (h : Cleave Y X m) (j : J) :
    Easy (X j) Y (m j) := .of (h.peer j) (h.fare j)

lemma Cleave.easy' (h : Cleave Y X m) (j : J) :
    Easy Y (X j) (fun i => (m j i)ᴴ) :=
  .of (h.peer j).symm (h.fare j).conjTranspose

lemma Cleave.nonempty (h : Cleave Y X m) : Nonempty J := by
  obtain ⟨i⟩ : Nonempty ι := (eventually_true (f := w.U)).exists.nonempty
  by_contra! empty
  have := h.sum i
  simp at this

end

variable [Sound] {W : Env ι} {Y Z : ThermalReg W.thermalScale}

lemma sends_sum {I : Type*} (s : Finset I) {y : Cell W Y} {z : Cell W Z} (M : I → PMat Z Y)
    (p : ComparableDims W.thermalScale Y Z) (h : ∀ j, Sends y z (M j)) :
    Sends y z (fun i => ∑ j ∈ s, M j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero _ _ p
  | insert j s hj hs => simp only [Finset.sum_insert hj]; exact (h j).add hs

section
variable {y y' : Cell W Y} {z : Cell W Z} {X : J → ThermalReg W.thermalScale}
variable {x x' : ∀ j, Cell W (X j)} {m : ∀ j, PMat Y (X j)}

namespace Splice

lemma pulls (s : Splice y x m) (j : J) : Pulls (x j) y (m j) :=
  .of_inverse (s.cleave.iso j) (s.left j) (s.right j)

lemma pushes (s : Splice y x m) (j : J) : Pushes y (x j) (fun i => (m j i)ᴴ) :=
  .of_inverse (s.cleave.iso j) (s.right j) (s.left j)

lemma sends_iff (s : Splice y x m) {M : PMat Z Y} :
    Sends y z M ↔ ∀ j, Sends (x j) z (fun i => M i * m j i) := by
  refine ⟨fun h j => (s.left j).trans h, fun h => ?_⟩
  obtain ⟨j⟩ := s.cleave.nonempty
  apply (sends_sum Finset.univ _ ((s.cleave.peer j).symm.trans (h j).peer)
    (fun k => (s.right k).trans (h k))).congr
  intro i
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum, s.cleave.sum, Matrix.mul_one]

lemma sends_to_iff (s : Splice y x m) {M : PMat Y Z} :
    Sends z y M ↔ ∀ j, Sends z (x j) (fun i => (m j i)ᴴ * M i) := by
  refine ⟨fun h j => h.trans (s.right j), fun h => ?_⟩
  obtain ⟨j⟩ := s.cleave.nonempty
  apply (sends_sum Finset.univ _ ((h j).peer.trans (s.cleave.peer j))
    (fun k => (h k).trans (s.left k))).congr
  intro i
  simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, s.cleave.sum, Matrix.one_mul]

lemma le_iff (s : Splice y x m) : y ≤ y' ↔ ∀ j, Sends (x j) y' (m j) := by
  simp [← sends_one, s.sends_iff]

lemma ge_iff (s : Splice y x m) : y' ≤ y ↔ ∀ j, Sends y' (x j) (fun i => (m j i)ᴴ) := by
  simp [← sends_one, s.sends_to_iff]

lemma mono (s : Splice y x m) (t : Splice y' x' m) (h : ∀ j, x j ≤ x' j) :
    y ≤ y' :=
  s.le_iff.mpr (fun j => (t.left j).pre (h j))

lemma compare (s : Splice y x m) (t : Splice y' x' m) :
    y ≤ y' ↔ ∀ j, x j ≤ x' j :=
  ⟨fun e j => (s.pushes j).mono (t.pushes j) e, s.mono t⟩

lemma unique (s : Splice y x m) (t : Splice y' x m) :
    y = y' :=
  le_antisymm (s.mono t fun _ => le_rfl) (t.mono s fun _ => le_rfl)

lemma shift_by (s : Splice y x m) (r : ℝ) :
    Splice (shift y r) (fun j => shift (x j) r) m :=
  ⟨s.cleave, fun j => (s.left j).shift r, fun j => (s.right j).shift r⟩

lemma strip (s : Splice y x m) (t : Splice y' x' m) (r : ℝ) :
    Strip y y' r ↔ ∀ j, Strip (x j) (x' j) r := by
  rw [Strip, t.compare (s.shift_by _), s.compare (t.shift_by _), ← forall_and]
  rfl

lemma join (s : Splice y x m) (t : Splice y' x' m) :
    Splice (y ⊔ y') (fun j => x j ⊔ x' j) m :=
  ⟨s.cleave, fun j => (s.left j).sup (t.left j), fun j => (s.right j).sup (t.right j)⟩

lemma meet (s : Splice y x m) (t : Splice y' x' m) :
    Splice (y ⊓ y') (fun j => x j ⊓ x' j) m :=
  ⟨s.cleave, fun j => (s.left j).inf (t.left j), fun j => (s.right j).inf (t.right j)⟩

end Splice

lemma Cleave.origin (h : Cleave Y X m) :
    Splice (cellO W Y) (fun j => cellO W (X j)) m :=
  ⟨h, fun j => .origin_zero (h.peer j) (h.fare j),
    fun j => .origin_zero (h.peer j).symm (h.fare j).conjTranspose⟩

namespace Splice

lemma rise (s : Splice y x m) (j : J)
    (e : x j ≤ x' j) (f : ∀ k, k ≠ j → x k = x' k) :
    Splice (spill (x' j) y (m j)) x' m := by
  have h := s.cleave.easy j
  refine ⟨s.cleave, fun k => ?_, fun k => h.spill_sends_iff.mpr ?_⟩
  · by_cases ne : k = j
    · subst k; exact h.sends_spill ..
    · rw [← f k ne]
      exact (s.left k).post (h.le_spill ..)
  · by_cases ne : k = j
    · subst k
      simp only [s.cleave.iso]
      exact ⟨.refl _, (s.right j).post e⟩
    · rw [← f k ne]
      simp only [s.cleave.ortho ne]
      exact ⟨.zero _ _ (h.peer.trans (s.cleave.peer k).symm), s.right k⟩

lemma dip (s : Splice y x m) (j : J)
    (e : x' j ≤ x j) (f : ∀ k, k ≠ j → x k = x' k) :
    Splice (crop y (x' j) (fun i => (m j i)ᴴ)) x' m := by
  have h := s.cleave.easy' j
  refine ⟨s.cleave, fun k => h.sends_crop_iff.mpr ?_, fun k => ?_⟩
  · by_cases ne : k = j
    · subst k
      simp only [s.cleave.iso]
      exact ⟨(s.left j).pre e, .refl _⟩
    · rw [← f k ne]
      simp only [s.cleave.ortho (Ne.symm ne)]
      exact ⟨s.left k, .zero _ _ ((s.cleave.peer k).trans h.peer)⟩
  · by_cases ne : k = j
    · subst k; exact h.crop_sends ..
    · rw [← f k ne]
      exact (s.right k).pre (h.crop_le ..)

lemma rise_unique (s : Splice y x m) (t : Splice y' x' m) (j : J)
    (e : x j ≤ x' j) (f : ∀ k, k ≠ j → x k = x' k) :
    spill (x' j) y (m j) = y' :=
  (s.rise j e f).unique t

lemma dip_unique (s : Splice y x m) (t : Splice y' x' m) (j : J)
    (e : x' j ≤ x j) (f : ∀ k, k ≠ j → x k = x' k) :
    crop y (x' j) (fun i => (m j i)ᴴ) = y' :=
  (s.dip j e f).unique t

end Splice

omit [Sound] in
/-- Change coordinates one at a time (finite). -/
lemma alter {A : J → Type*} {a b : ∀ j, A j} (P : (∀ j, A j) → Prop) (ha : P a)
    (step : ∀ j u v, u j = a j → v j = b j → (∀ k, k ≠ j → u k = v k) → P u → P v) :
    P b := by
  classical
  have reach (s : Finset J) : P (fun j => if j ∈ s then b j else a j) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | insert j s hj ih =>
      refine step j _ _ (ite_eq_right hj) (ite_eq_left (Finset.mem_insert_self ..)) ?_ ih
      intro k hk
      simp [hk]
  simpa using reach Finset.univ

lemma Cleave.exists_splice (h : Cleave Y X m) (x : ∀ j, Cell W (X j)) :
    ∃ y, Splice y x m := by
  let o := fun j => cellO W (X j)
  have ho : ∃ y, Splice y o m := ⟨_, h.origin⟩
  have hmin : ∃ y, Splice y (o ⊓ x) m :=
    alter (fun v => ∃ y, Splice y v m) ho (by
      rintro j u v e e' f ⟨_, hu⟩
      exact ⟨_, hu.dip j (by rw [e, e']; exact inf_le_left) f⟩)
  exact alter (fun v => ∃ y, Splice y v m) hmin (by
    rintro j u v e e' f ⟨_, hu⟩
    exact ⟨_, hu.rise j (by rw [e, e']; exact inf_le_right) f⟩)

lemma Cleave.splicing (h : Cleave Y X m) (x : ∀ j, Cell W (X j)) :
    Splice (splice Y x m) x m :=
  Classical.epsilon_spec (h.exists_splice x)

lemma Splice.splice_eq (s : Splice y x m) :
    splice Y x m = y := (s.cleave.splicing _).unique s

/-! ### Volume, gap, leak -/

variable {d : Bulk ι}

lemma Splice.mass_dif_single (s : Splice y x m) (t : Splice y' x' m) (j : J)
    (e : x j ≤ x' j) (f : ∀ k, k ≠ j → x k = x' k) (p : W.Fits Y.bulk d) :
    mass d y' - mass d y = mass d (x' j) - mass d (x j) := by
  have h := s.cleave.easy j
  rw [← s.rise_unique t j e f, ← dLeak_eq,
    h.dLeak_crop _ _ (h.peer.fits.trans p), h.crop_pull (s.pulls j), inf_eq_right.mpr e]

lemma Splice.mass_dif_one (s : Splice y x m) (t : Splice y' x' m) (j : J)
    (f : ∀ k, k ≠ j → x k = x' k) (p : W.Fits Y.bulk d) :
    mass d y' - mass d y = mass d (x' j) - mass d (x j) := by
  rw [← sub_sub_sub_cancel_right _ _ (mass d (y ⊓ y')),
    (s.meet t).mass_dif_single t j inf_le_right
      (fun k hk => inf_eq_right.mpr (f k hk).ge) p,
    (s.meet t).mass_dif_single s j inf_le_left
      (fun k hk => inf_eq_left.mpr (f k hk).le) p,
    sub_sub_sub_cancel_right]

lemma Splice.mass_eq (s : Splice y x m) (p : W.Fits Y.bulk d) :
    mass d y = ∑ j, mass d (x j) := by
  let P (u : ∀ j, Cell W (X j)) := mass d (splice Y u m) = ∑ j, mass d (u j)
  have h : P (fun j => cellO W (X j)) := by
    unfold P
    rw [s.cleave.origin.splice_eq]
    simp [mass]
  rw [← s.splice_eq]
  refine alter (b := x) P h ?_
  unfold P
  intro j u v _ _ f e
  rw [← sub_left_inj (a := mass d (splice Y u m)),
    (s.cleave.splicing u).mass_dif_one (s.cleave.splicing v) j f p,
    e, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => by rw [f k hk, sub_self])]

lemma Splice.vol_eq (s : Splice y x m) :
    vol y = ∑ j, mass Y.bulk (x j) := by
  rw [← mass_self, s.mass_eq (W.fits_refl _)]

lemma Splice.gap_eq (s : Splice y x m) (t : Splice y' x' m) :
    gap y y' = ∑ j, W.ratio (X j).bulk Y.bulk * gap (x j) (x' j) := by
  rw [gap, (s.join t).vol_eq, t.vol_eq, ← Finset.sum_sub_distrib]
  simp only [mass, gap, mul_sub]

variable {U : J → ThermalReg W.thermalScale} {u : ∀ j, Cell W (U j)} {n : ∀ j, PMat Z (U j)}
variable {M : PMat Z Y} {b : ∀ j, PMat (U j) (X j)}

lemma Splice.block_sends_iff (s : Splice y x m) (t : Splice z u n)
    (e : ∀ j i, M i * m j i = n j i * b j i) :
    Sends y z M ↔ ∀ j, Sends (x j) (u j) (b j) := by
  rw [s.sends_iff]
  exact forall_congr' (fun j => by rw [(t.pulls j).sends_iff]; simp_rw [e])

lemma Splice.spilled (s : Splice y x m) (t : Splice z u n)
    (h : Easy Y Z M) (k : ∀ j, Easy (X j) (U j) (b j))
    (e : ∀ j i, M i * m j i = n j i * b j i) :
    Splice (spill y z M) (fun j => spill (x j) (u j) (b j)) n := by
  obtain ⟨v, sv⟩ := t.cleave.exists_splice (fun j => spill (x j) (u j) (b j))
  have eq : spill y z M = v := by
    refine eq_of_forall_ge_iff fun w => ?_
    rw [h.spill_le, sv.le_iff, t.le_iff, s.sends_iff, ← forall_and]
    exact forall_congr' (fun j => by rw [(k j).spill_sends_iff]; simp_rw [e])
  rwa [eq]

lemma Splice.cropped (s : Splice y x m) (t : Splice z u n)
    (h : Easy Y Z M) (k : ∀ j, Easy (X j) (U j) (b j))
    (e : ∀ j i, (n j i)ᴴ * M i = b j i * (m j i)ᴴ) :
    Splice (crop y z M) (fun j => crop (x j) (u j) (b j)) m := by
  obtain ⟨v, sv⟩ := s.cleave.exists_splice (fun j => crop (x j) (u j) (b j))
  have eq : crop y z M = v := by
    refine eq_of_forall_le_iff fun w => ?_
    rw [h.le_crop, sv.ge_iff, s.ge_iff, t.sends_to_iff, ← forall_and]
    exact forall_congr' (fun j => by rw [(k j).sends_crop_iff]; simp_rw [e])
  rwa [eq]

lemma Splice.block_dLeak (s : Splice y x m) (t : Splice z u n)
    (h : Easy Y Z M) (k : ∀ j, Easy (X j) (U j) (b j))
    (e : ∀ j i, M i * m j i = n j i * b j i) (p : W.Fits Z.bulk d) :
    dLeak d y z M = ∑ j, dLeak d (x j) (u j) (b j) := by
  simp only [dLeak_eq, (s.spilled t h k e).mass_eq p, t.mass_eq p, Finset.sum_sub_distrib]

end

/-! ## Amplification

`spill_pack`, `crop_pack` follow
`Schanuel.Presentation.TensorMaps` (`Pulls.pack_left` etc.;
modified).
-/

section
omit [Sound]
variable {w : ThermalScale ι} {X Y Z T : ThermalReg w}

lemma Easy.kron {M : PMat Y X} {N : PMat T Z} (h : Easy X Y M) (k : Easy Z T N) :
    Easy (X ◇ Z) (Y ◇ T) (fun i => M i ⊗ₖ N i) := by
  obtain ⟨_, H⟩ := h.exists_fare
  obtain ⟨_, K⟩ := k.exists_fare
  exact .of (h.peer.prod k.peer) (H.kron K)

lemma Easy.amp {M : PMat Y X} (h : Easy X Y M) (Z : ThermalReg w) :
    Easy (X ◇ Z) (Y ◇ Z) (fun i => M i ⊗ₖ 1) := h.kron Easy.one

end

section
variable [HasCellAction]
variable {X : ThermalReg W.thermalScale} {M : PMat Y X}

lemma Easy.spill_pack [HasInterchange] (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (z : Cell W Z) :
    spill (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) = spill x y M ⊠ z := by
  have r := W.fits_refl Y.bulk
  have s := W.fits_refl Z.bulk
  obtain ⟨a, ha, ea⟩ := x.small_plate h.peer.fits
  obtain ⟨b, hb, eb⟩ := y.small_plate r
  obtain ⟨c, hc, ec⟩ := z.small_plate s
  have e : (a.merge b M).lat = (spill x y M).plate r := by
    rw [Rep.merge_lat, ea, eb, h.spill_plate]
  apply Cell.plate_injective (pack_fits W Y Z r s) (pack_fits' W Y Z r s)
  dsimp only
  rw [(h.amp Z).spill_plate, Cell.pack_plate h.peer.back s ha hc ea ec,
    Cell.pack_plate r s hb hc eb ec, Cell.pack_plate r s (ha.merge hb M) hc e ec]
  exact (Rep.prod_merge a b c (.reg ..) M (ha.accurate hc) (hb.accurate hc)
    ((ha.guardAlong hb M).accurate hc) ((ha.merge hb M).accurate hc)).symm

lemma Easy.crop_pack (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (z : Cell W Z) :
    crop (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) = crop x y M ⊠ z := by
  have r := W.fits_refl X.bulk
  have s := W.fits_refl Z.bulk
  obtain ⟨a, ha, ea⟩ := x.small_plate r
  obtain ⟨b, hb, eb⟩ := y.small_plate h.peer.back
  obtain ⟨c, hc, ec⟩ := z.small_plate s
  have e : (a.guardAlong b M).lat = (crop x y M).plate r := by
    rw [Rep.guardAlong_lat, ea, eb, h.crop_plate]
  apply Cell.plate_injective (pack_fits W X Z r s) (pack_fits' W X Z r s)
  dsimp only
  rw [(h.amp Z).crop_plate, Cell.pack_plate r s ha hc ea ec,
    Cell.pack_plate h.peer.fits s hb hc eb ec, Cell.pack_plate r s (ha.guardAlong hb M) hc e ec]
  exact (Rep.prod_guard ..).symm

lemma Easy.leak_pack [HasInterchange] (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (z : Cell W Z) :
    leak (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) = leak x y M := by
  rw [leak, h.spill_pack, LatticeAction.vol_pack, LatticeAction.vol_pack, add_sub_add_right_eq_sub]; rfl

end

omit [Sound] in
lemma Cleave.amp {w : ThermalScale ι} {Y : ThermalReg w} {X : J → ThermalReg w} {m : ∀ j, PMat Y (X j)}
    (h : Cleave Y X m) (Z : ThermalReg w) :
    Cleave (Y ◇ Z) (fun j => X j ◇ Z) (fun j i => m j i ⊗ₖ 1) where
  peer j := (h.peer j).prod (.refl _)
  iso j i := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, h.iso]; simp
  ortho e i := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, h.ortho e, zero_kronecker]
  sum i := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    calc
      _ = (∑ j, m j i * (m j i)ᴴ) ⊗ₖ 1 := by
        ext; simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
      _ = _ := by rw [h.sum, one_kronecker_one]

lemma Splice.amp [HasCellAction] [HasInterchange] {X : J → ThermalReg W.thermalScale} {m : ∀ j, PMat Y (X j)}
    {y : Cell W Y} {x : ∀ j, Cell W (X j)}
    (s : Splice y x m) (z : Cell W Z) :
    Splice (y ⊠ z) (fun j => x j ⊠ z) (fun j i => m j i ⊗ₖ 1) where
  cleave := s.cleave.amp Z
  left j := (s.left j).pack_left z
  right j := ((s.right j).pack_left z).congr fun i => by
    rw [conjTranspose_kronecker, conjTranspose_one]

/-! ## The film -/

variable [DecidableEq J] [Nonempty J]

section

omit [Sound]
variable {w : ThermalScale ι} (X D : ThermalReg w)

lemma striplet_apply (j : J) (i : ι) (a b) :
    striplet X D j i a b = if (b.1, j, b.2) = a then 1 else 0 := by
  simp [striplet, probe_apply]

lemma striplet_star_mul (j : J) (i : ι) {Z : Type}
    (M : Matrix ((reel X D J) i) Z ℂ) :
    (striplet X D j i)ᴴ * M = M.submatrix (fun p => (p.1, j, p.2)) id := by
  rw [striplet, conjTranspose_conjTranspose, probe_mul]

lemma mul_striplet (j : J) (i : ι) {Z : Type}
    (M : Matrix Z ((reel X D J) i) ℂ) :
    M * striplet X D j i = M.submatrix id (fun p => (p.1, j, p.2)) := by
  apply conjTranspose_injective
  rw [conjTranspose_mul, striplet_star_mul]
  rfl

variable (J)

lemma reel_peer : ComparableDims w (X ◇ D).toReg (reel X D J) :=
  (ComparableDims.refl _).prod (ComparableDims.const_left ..).symm

lemma cleave_striplet :
    Cleave (reel X D J) (fun _ : J => X ◇ D) (striplet X D) := by
  have sel (j k : J) (i) :
      (striplet X D j i)ᴴ * striplet X D k i = if j = k then 1 else 0 := by
    rw [striplet_star_mul]
    ext ⟨_, _⟩ ⟨_, _⟩
    by_cases h : j = k
    · subst j
      simp [striplet_apply, Matrix.one_apply, eq_comm]
    · rw [ite_eq_right h]; simp [striplet_apply, Ne.symm h]
  refine ⟨fun _ => reel_peer .., fun j i => (sel ..).trans (ite_eq_left rfl),
    fun e i => (sel ..).trans (ite_eq_right e), fun i => ?_⟩
  let S := ∑ j : J, striplet X D j i * (striplet X D j i)ᴴ
  ext a ⟨x, k, d⟩
  change J at k
  have h : S * striplet X D k i =
      (1 : Matrix ((reel X D J) i) ((reel X D J) i) ℂ) * striplet X D k i := by
    simp only [S, Matrix.sum_mul, Matrix.mul_assoc, sel]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp
    · intro j _ hj; simp [hj]
  rw [mul_striplet, mul_striplet] at h
  exact congrFun (congrFun h a) (x, d)

end

open LatticeAction

variable [HasCellAction] {X : ThermalReg W.thermalScale} (D : ThermalReg W.thermalScale)

lemma splice_film (x : J → Cell W X) :
    Splice (film D x) (fun j => x j ⊠ cellO W D) (striplet X D) :=
  (cleave_striplet ..).splicing _

lemma film_origin (X : ThermalReg W.thermalScale) :
    film D (fun _ : J => cellO W X) = cellO W (reel X D J) :=
  (splice_film ..).unique (by
    rw [← (HasCellAction.wired W).base_pair]
    exact (cleave_striplet ..).origin)

lemma strip_film (x x' : J → Cell W X) (r : ℝ) :
    Strip (film D x) (film D x') r ↔ ∀ j, Strip (x j) (x' j) r := by
  rw [(splice_film ..).strip (splice_film ..)]
  simp_rw [strip_pack_right]

lemma film_shift (x : J → Cell W X) (r : ℝ) :
    film D (fun j => shift (x j) r) = shift (film D x) r :=
  (splice_film ..).unique (by
    simpa only [shift_pack] using (splice_film D x).shift_by r)

lemma vol_film (x : J → Cell W X) :
    vol (film D x) = ∑ j, W.ratio (X ◇ D).bulk (reel X D J).bulk * vol (x j) := by
  rw [(splice_film ..).vol_eq]
  simp [mass]

lemma film_const [HasInterchange] (x : Cell W X) :
    film D (fun _ : J => x) = x ⊠ cellO W (ThermalReg.const W.thermalScale J ◇ D) := by
  let A := ThermalReg.const W.thermalScale J ◇ D
  have h : ComparableDims W.thermalScale A D := ComparableDims.const_left ..
  let p (j : J) : PMat D A := fun _ => probe (Prod.mk j)
  have f (j) : Fare W (p j) 0 := by
    apply Fare.orth
    intro i
    unfold p
    rw [probe_mul]
    change (probe (fun a : D i => ((j, a) : J × D i)))ᴴ.submatrix _ id = _
    ext a b
    simp only [submatrix_apply, conjTranspose_apply, probe_apply, Matrix.one_apply,
      id, Prod.mk.injEq, true_and]
    simp [eq_comm]
  have e (j i) : (striplet X D j i)ᴴ = (1 : Matrix (X i) (X i) ℂ) ⊗ₖ p j i := by
    rw [striplet, conjTranspose_conjTranspose]
    ext ⟨a, _⟩ ⟨b, _⟩
    by_cases h : a = b <;> simp [p, probe_apply, h]
  apply (splice_film ..).unique
  refine ⟨cleave_striplet .., fun j => ?_, fun j => ?_⟩
  · have u := Sends.origin_zero h.symm (f j).conjTranspose
    refine (u.pack_right x).congr fun i => ?_
    rw [← conjTranspose_conjTranspose (striplet X D j i), e, conjTranspose_kronecker,
      conjTranspose_one]
  · exact ((Sends.origin_zero h (f j)).pack_right x).congr fun i => (e ..).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
