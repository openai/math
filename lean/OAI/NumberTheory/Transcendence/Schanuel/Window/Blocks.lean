module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.Jets
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Frame
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.BlockMaps

/-!
# A packed sample state

Pack the coarse arcs by `patch_sum`. Weights uniform, in a grid
'block' per arc of length k. Volume and transport under phase
and spray.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Filter Matrix Metric Presentation ShiftedLattice Circuit
open scoped Topology Matrix.Norms.L2Operator Kronecker

variable {ι : Type} [Sound] [HasCellAction] [HasInterchange] {W : Env ι} {X : ThermalReg W.thermalScale}

open Circuit.LatticeAction

section
variable {A B : ThermalReg W.thermalScale} {M : Mats B.toFrame A} {x y : Cell W X} {r : ℝ}

lemma send_cost (p : ComparableDims W.thermalScale A B) (h : Fare W.thermalScale M r)
    (e : shift x r ≤ y) :
    Sends (cellO W A ⊠ x) (cellO W B ⊠ y) (fun i => M i ⊗ₖ 1) :=
  ((Sends.origin p h).pack_left x).post (by rwa [shift_pack, ← pack_shift, le_pack_left])

lemma send_free (p : ComparableDims W.thermalScale A B) (h : Fare W.thermalScale M 0)
    (e : x ≤ y) :
    Sends (cellO W A ⊠ x) (cellO W B ⊠ y) (fun i => M i ⊗ₖ 1) :=
  send_cost p h (by rwa [shift_zero])

end

namespace Tune

variable {a P : ℕ} [NeZero P] {p : Fin P}
  {m k : ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (k i)]
  {R ε δ : ℝ} (t : Tune W.thermalScale a R ε δ p m k)

structure Blocked (x : Fin a → Cell W X) (base : Cell W X)
    (s : Cell W (beltP P m ◇ X)) : Prop where
  volume : vol s = (∑ i, vol (x i)) / a
  out : ∀ {C} {z : Cell W C} {T},
    Sends s z T ↔ Sends (cellO W (beltP P m) ⊠ base) z T ∧
      ∀ b, Sends (cellO W (rackP k) ⊠ x b) z
        (fun i => T i * (inject (t.block i) b ⊗ₖ 1))

omit [Sound] [HasCellAction] [HasInterchange] [NeZero P] [∀ i, NeZero (m i)] [∀ i, NeZero (k i)] in
lemma fareInject (b : Fin a) :
    Fare W.thermalScale (fun i => inject (t.block i) b) 0 :=
  .isometry (fun _ => inject_iso ..)

lemma exists_blocked (ha : 0 < a) (x : Fin a → Cell W X) (base : Cell W X)
    (hx : ∀ b, base ≤ x b) :
    ∃ s, t.Blocked x base s := by
  have peer := (t.block_peer ha).symm
  have ha' : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have ratio : W.ratio (rackP k ◇ X).bulk (beltP P m ◇ X).bulk = 1 / a := by
    apply tendsto_nhds_unique (peer.prod (.refl X.toReg)).limit
    refine tendsto_const_nhds.congr fun i => ?_
    symm
    rw [div_eq_iff ((beltP P m ◇ X).dim_pos i).ne',
        Frame.dim_prod, Frame.dim_prod, t.block_dim, mul_assoc, one_div, inv_mul_cancel_left₀ ha']
  obtain ⟨s,v,o⟩ := patch_sum Finset.univ (fun b => cellO W (rackP k) ⊠ x b)
    _ _
    (y := cellO W (beltP P m) ⊠ base)
    (fun b => send_free peer (t.fareInject b) (le_refl base))
    (fun b => send_free peer.symm (t.fareInject b).conjTranspose le_rfl)
    (fun b i => by rw [← mul_kronecker_mul, inject_iso, Matrix.one_mul, one_kronecker_one])
    (fun b c h i => by rw [← mul_kronecker_mul, inject_cross _ h, zero_kronecker])
    (fun b => le_pack le_rfl (hx b))
  refine ⟨s,?_,by simpa only [Finset.mem_univ, forall_true_left] using @o⟩
  rw [v, ratio]
  simp [Finset.sum_sub_distrib]
  rw [sub_mul, mul_comm _ (vol base), mul_assoc (vol base), mul_inv_cancel₀ ha', mul_one,
    add_sub_cancel, div_eq_mul_inv]

namespace Blocked

variable {t} {x : Fin a → Cell W X} {base : Cell W X}
    {s : Cell W (beltP P m ◇ X)}

omit [HasInterchange] in
lemma base_le (h : t.Blocked x base s) : cellO W (beltP P m) ⊠ base ≤ s :=
  sends_one.mp (h.out.mp (.refl s)).1

omit [HasInterchange] in
lemma summand (h : t.Blocked x base s) (b : Fin a) :
    Sends (cellO W (rackP k) ⊠ x b) s (fun i => inject (t.block i) b ⊗ₖ 1) :=
  ((h.out.mp (.refl s)).2 b).congr fun _ => Matrix.one_mul _

lemma le (h : t.Blocked x base s) (ha : 0 < a) {z : Cell W X}
    (hb : base ≤ z) (hx : ∀ b, x b ≤ z) :
    s ≤ cellO W (beltP P m) ⊠ z := by
  rw [← sends_one, h.out, sends_one, le_pack_left]
  exact ⟨hb, fun b => (send_free (t.block_peer ha).symm (t.fareInject b) (hx b)).congr
    fun i => (Matrix.one_mul _).symm⟩

lemma strip (ha : 0 < a) {y : Cell W X}
    (h : t.Blocked x (shift y (-R)) s) (hx : ∀ b, Strip (x b) y R) :
    Strip s (cellO W (beltP P m) ⊠ y) R := by
  rw [Strip, ← pack_shift, ← shift_neg_le_iff, ← pack_shift]
  have hy := hx ⟨0,ha⟩
  exact ⟨h.le ha (hy.lower.trans hy.1) (fun b => (hx b).1), h.base_le⟩

private lemma contract (A : ThermalReg W.thermalScale) (z : Cell W X) (d : ∀ i, A i → ℂ)
    (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    Sends (cellO W A ⊠ z) (cellO W A ⊠ z) (fun i => diagonal (d i) ⊗ₖ 1) :=
  send_free (.refl _) (.of_bdd (.of_forall fun i => by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hd i))) le_rfl

lemma phase (h : t.Blocked x base s) (d : ∀ i, Fin (P * m i) → ℂ)
    (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    Sends s s (fun i => diagonal (d i) ⊗ₖ 1) := by
  refine h.out.mpr ⟨(contract _ _ d hd).post h.base_le, fun b => ?_⟩
  exact ((contract (rackP k) (x b) (fun i => d i ∘ tag (t.block i) b)
    (fun i _ => hd i _)).trans (h.summand b)).congr fun i => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, inject_diagonal]

lemma rim (ha : 0 < a) {y : Cell W X}
    (h : t.Blocked x (shift y (-R)) s) (hx : ∀ b, Strip (x b) y R)
    (z₀ : Circle) (z : ι → Circle) (hz : Tendsto z W.U (𝓝 z₀)) :
    ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
      Sends s (shift (cellO W (rackP m) ⊠ (x b ⊔ x c)) ε)
        (fun i => rimSpray p m z i ⊗ₖ 1) := by
  obtain ⟨b,c,hb,hc,f⟩ := t.rim_far ha z₀ z hz
  refine ⟨b,c,hb,hc,?_⟩
  rw [← pack_shift, h.out]
  have peer := belt_peer (w := W.thermalScale) P m
  refine ⟨send_cost peer (t.rim_fare z) (shift_le_shift_iff.mpr ((hx b).lower.trans le_sup_left)),
    fun d => ?_⟩
  have p' := (t.block_peer ha).symm.trans peer
  simp_rw [← mul_kronecker_mul, Matrix.one_mul]
  rcases eq_or_ne d b with rfl|e
  · exact send_cost p' (t.rim_beat z d) (shift_le_shift_iff.mpr le_sup_left)
  rcases eq_or_ne d c with rfl|e'
  · exact send_cost p' (t.rim_beat z d) (shift_le_shift_iff.mpr le_sup_right)
  apply send_cost p' (f d e e')
  rw [show ε - 2*R = -(R+R) + ε by ring, ← shift_shift, shift_le_shift_iff]
  exact (((hx b).trans (hx d).symm).lower.trans le_sup_left)

end Blocked

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Window
