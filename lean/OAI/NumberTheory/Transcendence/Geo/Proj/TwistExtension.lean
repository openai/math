module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Extension
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs

/-!
# Extension after twisting

A module satisfying the extension property (`ModSh.Extends`) on sufficiently
small compact opens has the same extension property for twists on qcqs opens.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {L : LineBundle R} {M : ModSh R} {U : Set X} {s : R.Raw}

private theorem extends_twist_kill {a : R.Raw}
    (he : M.Extends U a) {u : R.Rawˣ} (hu : L.RegOn U u)
    {m : M.Raw} (hm : M.TwRegOn L U m)
    (hz : ∀ x ∈ U, IsUnit (a x) → m x = 0) :
    ∃ n : ℕ, ∀ x ∈ U, (a x) ^ n • m x = 0 := by
  obtain ⟨n, hn⟩ := he.kill (hu.tw_iff.mp hm)
    (fun x hx h => by rw [Pi.smul_apply', hz x hx h, smul_zero])
  refine ⟨n, fun x hx => ?_⟩
  apply (LineBundle.isUnit_apply (u⁻¹) x).smul_left_cancel.mp
  rw [smul_comm, smul_zero]
  exact hn x hx

theorem Extends.twist {a : R.Raw} (he : M.Extends U a)
    {u : R.Rawˣ} (hu : L.RegOn U u) : (M.twist L).Extends U a where
  kill := extends_twist_kill he hu
  extend := by
    intro m hm
    obtain ⟨n, w, hw, e⟩ := he.extend
      ((hu.mono (V := {x ∈ U | IsUnit (a x)}) (fun _ h => h.1)).tw_iff.mp hm)
    refine ⟨n, _, hu.smul_twist hw, fun x hx h => ?_⟩
    apply (LineBundle.isUnit_apply (u⁻¹) x).smul_left_cancel.mp
    have he : (u⁻¹).val • u.val • w = w := by rw [← mul_smul, Units.inv_mul, one_smul]
    rw [show (u⁻¹).val x • (u.val • w) x = w x from congrFun he x, smul_comm]
    exact e x hx h

def TwistExtends (M : ModSh R) (L : LineBundle R) (U : Set X) (s : R.Raw) :=
  TwistExtension (A := M) (fun k => (M.twist (L ^ k)).sheets)
    (fun n x m => (s x) ^ n • m) U {x | IsUnit (s x)}

private theorem twistExtends_aux {a : R.Raw} (he : M.Extends U a)
    {u : R.Rawˣ} (hu : L.RegOn U u) :
    M.TwistExtends L U (u.val * a) := by
  have hi (x : X) : IsUnit ((u.val * a) x) ↔ IsUnit (a x) := by
    rw [Pi.mul_apply, IsUnit.mul_iff]
    exact and_iff_right (LineBundle.isUnit_apply u x)
  have huk (k : ℕ) : (L ^ k).RegOn U ↑(u ^ k) := by
    rw [Units.val_pow_eq_pow_val]; exact hu.pow k
  constructor
  · intro k m m' hm hm' hz
    obtain ⟨n, hn⟩ := (he.twist (huk k)).kill (hm.sub hm')
      (fun x hx h => sub_eq_zero.mpr (hz x ⟨hx, (hi x).mpr h⟩))
    exact ⟨n, fun x hx => by
      rw [← sub_eq_zero, ← smul_sub, Pi.mul_apply, mul_pow, mul_smul]
      have e : (a x) ^ n • (m x - m' x) = 0 := hn x hx
      rw [e, smul_zero]⟩
  · intro k m hm
    obtain ⟨n, w, hw, e⟩ := (he.twist (huk k)).extend
      (hm.mono (fun x hx => ⟨hx.1, (hi x).mpr hx.2⟩))
    change M.TwRegOn (L ^ k) U w at hw
    refine ⟨n, u.val ^ n • w, ?_, fun x hx => ?_⟩
    · change M.TwRegOn _ _ _
      rw [pow_add]
      exact hw.smul (hu.pow n)
    · rw [Pi.smul_apply', e x hx.1 ((hi x).mp hx.2), Pi.pow_apply, Pi.mul_apply,
        mul_pow, mul_smul]

theorem twistExtends_of_loc (ho : IsOpen U) (hc : IsCompact U)
    (hq : IsQuasiSeparated U) (hs : L.RegOn U s)
    (hl : ∀ W : Set X, IsOpen W → W ⊆ U →
      ∀ x ∈ W, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ W ∧ x ∈ V ∧
        ∀ a : R.Raw, R.RegOn V a → M.Extends V a) :
    M.TwistExtends L U s := by
  apply TwistExtension.of_loc ho hc hq
  · intro _ _ _ _
    rw [pow_add, mul_smul]
  · intro n k x hx m hm
    change M.TwRegAt (L ^ k) x m at hm
    change M.TwRegAt (L ^ (n + k)) x (s ^ n • m)
    rw [pow_add]
    exact hm.smul ((hs hx).pow n)
  · intro W o i x hx
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨W', hx', hu⟩ := hu.exists_regOn
    obtain ⟨V, vo, vc, vi, vx, ve⟩ := hl (W ∩ W') (o.inter W'.isOpen)
      (Set.inter_subset_left.trans i) x ⟨hx, hx'⟩
    have vi' := vi.trans Set.inter_subset_left
    refine ⟨V, vo, vc, vi', vx, ?_⟩
    change M.TwistExtends L V s
    have hu' := hu.mono (vi.trans Set.inter_subset_right)
    rw [← u.mul_inv_cancel_left s]
    exact twistExtends_aux (ve _ (fun _ hy => (hu' hy).frame_iff.mp
      (hs (i (vi' hy))))) hu'

theorem TwistExtends.kill (h : M.TwistExtends L U s)
    {m : M.Raw} (hm : M.RegOn U m)
    (hz : ∀ x ∈ U, IsUnit (s x) → m x = 0) :
    ∃ n : ℕ, ∀ x ∈ U, (s x) ^ n • m x = 0 := by
  have hm' : M.TwRegOn (L ^ 0) U m := by rwa [pow_zero, twRegOn_one]
  obtain ⟨n, hn⟩ := h.inj hm' ((M.twist _).regOn_zero U)
    (fun x hx => hz x hx.1 hx.2)
  exact ⟨n, fun x hx => (hn x hx).trans (smul_zero _)⟩

theorem TwistExtends.extend (h : M.TwistExtends L U s)
    {m : M.Raw} (hm : M.RegOn {x ∈ U | IsUnit (s x)} m) :
    ∃ (n : ℕ) (w : M.Raw), M.TwRegOn (L ^ n) U w ∧
      ∀ x ∈ U, IsUnit (s x) → w x = (s x) ^ n • m x := by
  have hm' : M.TwRegOn (L ^ 0) {x ∈ U | IsUnit (s x)} m := by
    rwa [pow_zero, twRegOn_one]
  obtain ⟨n, w, hw, e⟩ := h.surj hm'
  exact ⟨n, w, hw, fun x hx hu => e x ⟨hx, hu⟩⟩

end OAI.NumberTheory.Transcendence.ModSh
