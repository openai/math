module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.Support
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
import OAI.NumberTheory.Transcendence.Schanuel.Window.Blocks

/-!
# Disk supports from mode tails
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Filter Matrix Metric Presentation ShiftedLattice Circuit
open scoped Topology Kronecker

section

variable {ι : Type} [Sound] [HasCellAction] [HasInterchange] {W : Env ι} {X : ThermalReg W.thermalScale}
  {a P : ℕ} [NeZero P] {p : Fin P}
  {m k : ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (k i)]
  {R ε δ : ℝ} (t : Tune W.thermalScale a R ε δ p m k)
  (s : Cell W (beltP P m ◇ X))

namespace Tune

abbrev gate : (beltP P m ◇ X : ThermalReg W.thermalScale) ⇝ beltP P m ◇ X :=
  dftGate (fun i => P * m i) ⨷ idG

abbrev modes : Cell W (beltP P m ◇ X) :=
  run gate s

variable {t} {s}
  (ha : 0 < a) {x : Fin a → Cell W X} {y : Cell W X}
  (hx : ∀ b, Strip (x b) y R)
  (h : t.Blocked x (shift y (-R)) s)
include ha hx h

lemma strip_modes :
    Strip (modes s) (cellO W (beltP P m) ⊠ y) R := by
  rw [← run_dft_repeat, modes, LatticeAction.strip_run]
  exact h.strip ha hx

lemma strip_disk (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) {v : Cell W (rackP m ◇ X)}
    (hv : Pushes (scanTail p (modes s)) v (fun i => jets p m z i ⊗ₖ 1)) :
    Strip v (cellO W (rackP m) ⊠ y) (R+ε) := by
  let f := t.boundedSurj z hz
  have ht : Strip (scanTail p (modes s)) (cellO W (aisleP p m) ⊠ y) R := by
    rw [← scanTail_repeat]
    exact (scanTail_pulls p _).strip (scanTail_pulls p _) (strip_modes ha hx h)
  exact (hv.strip ((f.pushes _).pack_left y) ht).trans
    ((LatticeAction.strip_pack_right ..).mpr f.strip_origin)

lemma center_disk {v : Cell W (rackP m ◇ X)}
    (hv : Pushes (scanTail p (modes s)) v (fun i => jets p m 0 i ⊗ₖ 1)) :
    (∑ b, vol (x b)) / a - ε ≤ vol v := by
  have vs : v = scan p (modes s) :=
    hv.unique ((scan_pushes ..).congr fun i => by rw [jets_zero]; rfl)
  rw [← h.volume, vs, ← LatticeAction.vol_run gate s, sub_le_iff_le_add]
  have mono : Antitone (fun q : Fin P => scan q (modes s)) :=
    scan_antitone _ (dft_spin s (h.phase _ (by simp)))
  exact scan_flag.vol_early (modes s) p mono
    (fun q => by simpa only [scan_repeat] using scan_flag.strip (strip_modes ha hx h) q) t.early

lemma rim_disk (z₀ : Circle) (z : ι → Circle) (hz : Tendsto z W.U (𝓝 z₀))
    {v : Cell W (rackP m ◇ X)}
    (hv : Pushes (scanTail p (modes s)) v (fun i => jets p m (fun i => z i) i ⊗ₖ 1)) :
    ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
      v ≤ shift (cellO W (rackP m) ⊠ (x b ⊔ x c)) ε := by
  obtain ⟨b,c,hb,hc,step⟩ := h.rim ha hx z₀ z hz
  refine ⟨b,c,hb,hc,hv.le ?_⟩
  have back := (Cell.pushes_run gate s).inverse_sends gate.backward
  have back_eq (i) :
      (gate (P := P) (m := m) (X := X)).back i = (dft (P * m i))ᴴ ⊗ₖ 1 := rfl
  exact ((scanTail_pulls p _).sends.trans (back.trans step)).congr fun i => by
    rw [blot, back_eq, ← mul_kronecker_mul, ← mul_kronecker_mul,
      rimSpray_eq, Matrix.one_mul, Matrix.one_mul]

end Tune

end

public theorem Supports.of_estimates : HasInterchange → Supports := by
  classical
  intro _
  constructor
  intro ι _ _ W X a ha x y R hx ε hε
  obtain ⟨P,p,m,k,δ,pm,pk,t⟩ := exists_tune W.thermalScale ha (hx ⟨0,ha⟩).nonneg hε
  have : NeZero P := ⟨p.pos.ne'⟩
  obtain ⟨s,h⟩ := t.exists_blocked ha x _ (fun b => (hx b).lower)
  let v := scanTail p (Tune.modes s)
  let S : Disk.Pad W (rackP m ◇ X) := {
    src := aisleP p m ◇ X
    x := v
    mat := fun _ w => jetMatrix _ _ w ⊗ₖ 1
    hol := fun _ _ _ _ _ => (analyticAt_jetMatrix ..).mul analyticAt_const
    cost := ε
    boundedSurj := fun z hz => (t.boundedSurj z hz).kron_one X
    val := fun z =>
      if hz : ∀ i, ‖z i‖ ≤ 1 then
        ((t.boundedSurj z hz).kron_one X).push v
      else cellO W _
    pushes := fun z hz => by
      rw [dite_eq_left hz]
      exact ((t.boundedSurj z hz).kron_one X).pushes v
  }
  exact ⟨_,S,fun z hz => Tune.strip_disk ha hx h z hz (S.pushes z hz),
    Tune.center_disk ha hx h (S.pushes 0 (by simp)),
    fun z₀ z hz => Tune.rim_disk ha hx h z₀ z hz (S.pushes _ (by simp))⟩

end OAI.NumberTheory.Transcendence.Schanuel.Window
