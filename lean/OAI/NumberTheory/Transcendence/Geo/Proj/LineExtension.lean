module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistExtension
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme

/-!
# Twisted extension for quasi-coherent modules

On a qcqs scheme, a section over D(s) extends after multiplying by a
sufficiently high power of s and twisting accordingly. Also: suitable
extensions of line-bundle sections preserve the unit open.
-/

public section

open AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}} {L K : X.Line} {s : X.Raw} {M : ModSh X.𝒪}

namespace ModSh

theorem twistExtends_of_qcAt {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hq : IsQuasiSeparated U)
    (h : ∀ x ∈ U, M.QCAt x) (hs : L.RegOn U s) :
    M.TwistExtends L U s := by
  refine twistExtends_of_loc ho hc hq hs fun W o i x hx => ?_
  obtain ⟨V, ha, hv, j⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨W, o⟩) hx
  exact ⟨V, V.isOpen, ha.isCompact, j, hv, fun _ =>
    extends_of_qcAt V.isOpen ha.isCompact ha.isQuasiSeparated
      (fun _ hy => h _ (i (j hy)))⟩

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem QC.twistExtends (h : M.QC) (hs : L.Reg s) :
    M.TwistExtends L Set.univ s :=
  twistExtends_of_qcAt isOpen_univ isCompact_univ isQuasiSeparated_univ
    (fun x _ => h x) (hs.regOn _)

theorem QC.kill_line (h : M.QC) (hs : L.Reg s) {m : M.Raw} (hm : M.RegOn Set.univ m)
    (hz : ∀ x ∈ X.unitOpen s, m x = 0) :
    ∃ n : ℕ, s ^ n • m = 0 := by
  obtain ⟨n, hn⟩ := (h.twistExtends hs).kill hm
    (fun _ _ hu => hz _ (hs.mem_unitOpen.mpr hu))
  exact ⟨n, funext fun x => hn x trivial⟩

theorem QC.eventually_extend (h : M.QC) (hs : L.Reg s)
    {m : M.Raw} (hm : M.RegOn (X.unitOpen s) m) :
    ∀ᶠ n : ℕ in atTop, ∃ w : M.Raw, M.TwRegOn (L ^ n) Set.univ w ∧
      ∀ x ∈ X.unitOpen s, w x = (s x)^n • m x := by
  obtain ⟨k, w, hw, e⟩ := (h.twistExtends hs).extend
    (hm.mono (fun _ hx => hs.mem_unitOpen.mpr hx.2))
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨s^j • w, ?_, fun x hx => ?_⟩
  · rw [pow_add]
    exact hw.smul ((hs.regOn _).pow j)
  · rw [Pi.smul_apply', e x trivial (hs.mem_unitOpen.mp hx), Pi.pow_apply, pow_add, mul_smul]

end ModSh

namespace LineBundle

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem Reg.kill {t : X.Raw} (hs : L.Reg s) (ht : K.Reg t)
    (hz : ∀ x ∈ X.unitOpen s, t x = 0) :
    ∃ n : ℕ, s ^ n * t = 0 :=
  K.qc.kill_line hs (ht.regOn _) hz

theorem Reg.extend_simple {t : X.Raw} (hs : L.Reg s)
    (ht : K.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n * K).Reg w ∧
      ∀ x ∈ X.unitOpen s, w x = (s x)^n * t x :=
  (K.qc.eventually_extend hs ht).mono fun _ ⟨_, h, e⟩ => ⟨_, fun _ => h trivial, e⟩

/-- Extend preserving unit open (multiply by s once more). -/
theorem Reg.eventually_extend {t : X.Raw} (hs : L.Reg s)
    (ht : K.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n * K).Reg w ∧
      (∀ x ∈ X.unitOpen s, w x = (s x)^n * t x) ∧
      X.unitOpen w = X.unitOpen s ⊓ X.unitOpen t := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hs.extend_simple ht)
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  obtain _ | n := n
  · omega
  obtain ⟨w, hw, e⟩ := hk n (by omega)
  refine ⟨s * w, ?_, fun x hx => ?_, ?_⟩
  · rw [pow_succ', mul_assoc]
    exact hs.mul hw
  · rw [Pi.mul_apply, e x hx, pow_succ', mul_assoc]
  · rw [Scheme.unitOpen_mul]
    ext x
    refine and_congr_right fun hx => ?_
    change x ∈ X.unitOpen w ↔ x ∈ X.unitOpen t
    rw [hw.mem_unitOpen, (ht hx).mem_unitOpen, e x hx, IsUnit.mul_iff]
    exact and_iff_right ((hs.mem_unitOpen.mp hx).pow n)

theorem Reg.eventually_extend_func {t : X.Raw} (hs : L.Reg s)
    (ht : X.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n).Reg w ∧
      (∀ x ∈ X.unitOpen s, w x = (s x)^n * t x) ∧
      X.unitOpen w = X.unitOpen s ⊓ X.unitOpen t := by
  simpa only [mul_one] using hs.eventually_extend ht.line

end LineBundle

end OAI.NumberTheory.Transcendence
