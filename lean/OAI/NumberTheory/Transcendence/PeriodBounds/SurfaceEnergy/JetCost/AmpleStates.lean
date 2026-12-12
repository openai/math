module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Submean
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CommonAmplification

/-!
# Leak on ample states

After adding a spectator at the origin to sit both states, compute the leak raw,
independently of which spectator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology LatticeAction Matrix
open scoped Kronecker

variable {ι : Type} [Sound] [HasCellAction] {W : Env ι}
  {X Y Z A B : ThermalReg W.thermalScale} {M : PMat Y X}

section
variable {N : PMat B A}

lemma Easy.spill_run (h : Easy X Y M) (k : Easy A B N)
    (f : X ⇝ A) (g : Y ⇝ B)
    (e : ∀ i, g.mat i * M i = N i * f.mat i) (x : Cell W X) (y : Cell W Y) :
    run g (spill x y M) = spill (run f x) (run g y) N := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [(Cell.pushes_run ..).le_iff, h.spill_sends_iff, k.spill_le,
    (Cell.pushes_run ..).sends_iff, (Cell.pushes_run ..).le_iff]
  simp only [e]

lemma Easy.leak_run (h : Easy X Y M) (k : Easy A B N)
    (f : X ⇝ A) (g : Y ⇝ B)
    (e : ∀ i, g.mat i * M i = N i * f.mat i) (x : Cell W X) (y : Cell W Y) :
    leak (run f x) (run g y) N = leak x y M := by
  rw [leak, ← h.spill_run k f g e, vol_run, vol_run]
  rfl

end

/-! ## Padding -/

variable [Stabilize.{1,1}]

-- Matrix identity pattern as Schanuel.Leakage.Shear
omit [Stabilize.{1,1}] in
lemma Easy.leak_assoc (h : Easy X Y M)
    (x : Cell W ((X ◇ A) ◇ B)) (y : Cell W ((Y ◇ A) ◇ B)) :
    leak (run assocG x) (run assocG y) (fun i => M i ⊗ₖ 1) =
      leak x y (fun i => (M i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) ⊗ₖ 1) :=
  ((h.amp A).amp B).leak_run (h.amp (A ◇ B)) assocG assocG (fun i => by
    rw [MatrixIso.mat_assocG, MatrixIso.mat_assocG, Equiv.pmat_mul, Equiv.mul_pmat]
    ext ⟨_,_,_⟩ ⟨⟨_,_⟩,_⟩
    simp [Matrix.one_apply, ← ite_and, and_comm]) x y

omit [Stabilize.{1,1}] in
lemma Easy.leak_tail (h : Easy X Y M) (d : A ⇝ B)
    (x : Cell W (X ◇ A)) (y : Cell W (Y ◇ A)) :
    leak (run (idG ⨷ d) x) (run (idG ⨷ d) y) (fun i => M i ⊗ₖ 1) =
      leak x y (fun i => M i ⊗ₖ 1) :=
  (h.amp A).leak_run (h.amp B) (idG ⨷ d) (idG ⨷ d) (fun i => by
    rw [MatrixIso.mat_par, MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_idG,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one]) x y

variable {x : Stable (Cell W) X} {y : Stable (Cell W) Y}

lemma Seat.unique {u v : Cell W (X ◇ A)} (h : Seat A x u) (k : Seat A x v) :
    u = v :=
  dist_eq_zero.mp ((h.dist_eq k).trans (dist_self _))

lemma Seat.swap {u : Cell W (X ◇ (A ◇ B))} (h : Seat (A ◇ B) x u) :
    Seat (B ◇ A) x (run (idG ⨷ swapG) u) := by
  rw [Seat, Stable.pure_run, h, run_par, run_id, sOrigin_pack, run_swap, sOrigin_pack]

variable [HasInterchange]

namespace Easy

omit [Stabilize.{1,1}] in
lemma leak_extended (h : Easy X Y M) (x : Cell W (X ◇ A)) (y : Cell W (Y ◇ A))
    (b : Cell W B) :
    leak (run assocG (x ⊠ b)) (run assocG (y ⊠ b)) (fun i => M i ⊗ₖ 1) =
      leak x y (fun i => M i ⊗ₖ 1) := by
  rw [h.leak_assoc]
  exact (h.amp A).leak_pack ..

lemma sLeak_seat (h : Easy X Y M) {u : Cell W (X ◇ A)} {v : Cell W (Y ◇ A)}
    (hx : Seat A x u) (hy : Seat A y v) :
    sLeak x y M = leak u v (fun i => M i ⊗ₖ 1) := by
  let P := fun c => ∃ (D : ThermalReg W.thermalScale)
    (x' : Cell W (X ◇ D)) (y' : Cell W (Y ◇ D)),
    Seat D x x' ∧ Seat D y y' ∧ leak x' y' (fun i => M i ⊗ₖ 1) = c
  obtain ⟨B,u',v',hu,hv,e⟩ : P (sLeak x y M) :=
    Classical.epsilon_spec (p := P) ⟨_,A,u,v,hx,hy,rfl⟩
  rw [← e, ← h.leak_extended u' v' (cellO W A),
    (hu.extend A).unique (hx.extend B).swap,
    (hv.extend A).unique (hy.extend B).swap]
  rw [h.leak_tail, h.leak_extended]

lemma sLeak_pure (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    sLeak (Stable.pure x) (Stable.pure y) M = leak x y M := by
  rw [h.sLeak_seat (seat_pure X _) (seat_pure X _)]
  exact h.leak_pack ..

lemma sLeak_nonneg (h : Easy X Y M) (hx : Ample x) (hy : Ample y) :
    0 ≤ sLeak x y M := by
  obtain ⟨D,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  rw [h.sLeak_seat a b]
  exact (h.amp D).leak_nonneg ..

lemma sLeak_add (h : Easy X Y M) {N : PMat Y X} (k : Easy X Y N)
    (hx : Ample x) (hy : Ample y) :
    sLeak x y (M + N) ≤ sLeak x y M + sLeak x y N := by
  obtain ⟨D,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  rw [(h.add k).sLeak_seat a b, h.sLeak_seat a b, k.sLeak_seat a b]
  simp only [Pi.add_apply, add_kronecker]
  exact (h.amp D).leak_add (k.amp D) ..

lemma sLeak_shift (h : Easy X Y M) (hx : Ample x) (hy : Ample y) (r : ℝ) :
    sLeak (shift x r) (shift y r) M = sLeak x y M := by
  obtain ⟨D,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  rw [h.sLeak_seat (a.shift_by r) (b.shift_by r), h.sLeak_seat a b]
  exact (h.amp D).leak_shift ..

lemma sLeak_mul (h : Easy X Y M) {N : PMat Z Y} (k : Easy Y Z N)
    {z : Stable (Cell W) Z} (hx : Ample x) (hy : Ample y) (hz : Ample z) :
    sLeak x z (fun i => N i * M i) ≤ wideLeak Z.bulk x y M + sLeak y z N := by
  obtain ⟨A,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  obtain ⟨B,_,c⟩ := hz
  have p := a.extend B
  have q := b.extend B
  have r := (c.extend A).swap
  rw [wideLeak, (k.mul h).sLeak_seat p r, h.sLeak_seat p q, k.sLeak_seat q r]
  rw [← show W.ratio _ _ = W.ratio Y.bulk Z.bulk from ratio_amp Y Z (A ◇ B)]
  simpa only [← mul_kronecker_mul, Matrix.one_mul, dLeak] using
    (h.amp (A ◇ B)).leak_mul (k.amp (A ◇ B)) _ _ _

lemma sLeak_change (h : Easy X Y M) {x' : Stable (Cell W) X} {y' : Stable (Cell W) Y}
    (hx : Ample x) (hx' : Ample x') (hy : Ample y) (hy' : Ample y') :
    sLeak x y M ≤ sLeak x' y' M + W.ratio X.bulk Y.bulk * gap x x' + gap y' y := by
  obtain ⟨A,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  obtain ⟨B,⟨_,a'⟩,_,b'⟩ := seated_pair hx' hy'
  have p := a.extend B
  have q := b.extend B
  have r := (a'.extend A).swap
  have s := (b'.extend A).swap
  rw [h.sLeak_seat p q, h.sLeak_seat r s, ← p.gap_eq r, ← s.gap_eq q]
  rw [← show W.ratio _ _ = W.ratio X.bulk Y.bulk from ratio_amp X Y (A ◇ B)]
  exact (h.amp (A ◇ B)).leak_change ..

lemma sLeak_dist (h : Easy X Y M) {x' : Stable (Cell W) X} {y' : Stable (Cell W) Y}
    (hx : Ample x) (hx' : Ample x') (hy : Ample y) (hy' : Ample y') :
    |sLeak x y M - sLeak x' y' M| ≤ W.ratio X.bulk Y.bulk * dist x x' + dist y y' := by
  obtain ⟨A,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  obtain ⟨B,⟨_,a'⟩,_,b'⟩ := seated_pair hx' hy'
  have p := a.extend B
  have q := b.extend B
  have r := (a'.extend A).swap
  have s := (b'.extend A).swap
  rw [h.sLeak_seat p q, h.sLeak_seat r s, ← p.dist_eq r, ← q.dist_eq s]
  rw [← show W.ratio _ _ = W.ratio X.bulk Y.bulk from ratio_amp X Y (A ◇ B)]
  exact (h.amp (A ◇ B)).leak_dist ..

end Easy

lemma sLeak_one {z : Stable (Cell W) X}
    (hx : Ample x) (hz : Ample z) : sLeak x z 1 = gap x z := by
  obtain ⟨A,⟨_,a⟩,_,b⟩ := seated_pair hx hz
  rw [Easy.one.sLeak_seat a b, ← a.gap_eq b]
  simp only [Pi.one_apply, one_kronecker_one]
  exact leak_one _ _

omit [HasInterchange] in
lemma Seat.curry {u : Cell W (X ◇ (A ◇ B))} (h : Seat (A ◇ B) x u) :
    Seat B (x ⊠ sOrigin W A) (run (invG assocG) u) := by
  rw [Seat, Stable.pure_run, h, sOrigin_pack, run_inv_assoc]

omit [HasInterchange] in
lemma Ample.pad (hx : Ample x) (A : ThermalReg W.thermalScale) :
    Ample (x ⊠ sOrigin W A) :=
  let ⟨_,_,h⟩ := hx
  ⟨_,_, (h.extend A).swap.curry⟩

lemma Easy.sLeak_pad (h : Easy X Y M) (hx : Ample x) (hy : Ample y) (A : ThermalReg W.thermalScale) :
    sLeak (x ⊠ sOrigin W A) (y ⊠ sOrigin W A) (fun i => M i ⊗ₖ 1) =
      sLeak x y M := by
  obtain ⟨B,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  have p := (a.extend A).swap
  have q := (b.extend A).swap
  rw [(h.amp A).sLeak_seat p.curry q.curry, h.sLeak_seat p q,
    ← h.leak_assoc, run_inv', run_inv']

/-- Stable version of `Bright.subm_leak`, when both menus have separable
range (e.g. arising from continuous loops) and are ample. -/
lemma Gleam.subm_sLeak {g : Menu W.U → PMat Y X} (hg : Gleam X Y g)
    {x : Menu W.U → Stable (Cell W) X} {y : Menu W.U → Stable (Cell W) Y}
    (hx : Full x) (hy : Full y)
    (xs : TopologicalSpace.IsSeparable (Set.range x)) (xa : ∀ m, Ample (x m))
    (ys : TopologicalSpace.IsSeparable (Set.range y)) (ya : ∀ m, Ample (y m)) :
    Subm (fun m => sLeak (x m) (y m) (g m)) := by
  obtain ⟨A,hA⟩ := seated_separable xs (Set.forall_mem_range.mpr xa)
  obtain ⟨B,hB⟩ := seated_separable ys (Set.forall_mem_range.mpr ya)
  let D := A ◇ B
  have xD (m) : HasRawLift D (x m) :=
    let ⟨_,h⟩ := Set.forall_mem_range.mp hA m
    ⟨_, h.extend B⟩
  have yD (m) : HasRawLift D (y m) :=
    let ⟨_,h⟩ := Set.forall_mem_range.mp hB m
    ⟨_, (h.extend A).swap⟩
  choose u hu using xD
  choose v hv using yD
  have bu : Bright u :=
    (hx.tensor (Full.const _)).congr (fun m => (hu m).symm)
  have bv : Bright v :=
    (hy.tensor (Full.const _)).congr (fun m => (hv m).symm)
  exact (bu.subm_leak bv (hg.amp D)).congr fun m => ((hg.easy m).sLeak_seat (hu m) (hv m)).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
