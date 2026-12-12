module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LocalTests
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Reorder
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierArrayOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranchOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FillProof

/-!
# Optical tests
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice Circuit Window VolumeComparison Matrix

variable {K ι : Type} [Field K] [OperatorBounds]
variable {F : Pod ι} {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}
  {ω : Circle} {θ : Spin} {f f' : Spin → F.H X}

namespace PrescribedBranch

variable {y y' : F.H (a.hub w X)}

lemma FourierArray.le (h : a.FourierArray F w ω θ f y) (h' : a.FourierArray F w ω θ f' y')
    (hn : Cheap F.W.toPace w.all) (hd : Cheap F.W.toPace a.array)
    (k : ∀ t, f t ≤ f' t) : y ≤ y' :=
  sup_eq_right.mp ((h.sup h').unique
    ((funext fun _ => (sup_eq_right.mpr (k _)).symm) ▸ h') hn hd)

lemma FourierArray.strip (h : a.FourierArray F w ω θ f y) (h' : a.FourierArray F w ω θ f' y')
    (hn : Cheap F.W.toPace w.all) (hd : Cheap F.W.toPace a.array)
    {L} (k : ∀ t, Strip (f t) (f' t) L) : Strip y y' L :=
  ⟨h.le (h'.shift _) hn hd fun t => (k t).1,
    h'.le (h.shift _) hn hd fun t => (k t).2⟩

end PrescribedBranch

namespace Optic

open PrescribedBranch
variable {o : Optic F a w X}

lemma scan_hub (x : F.H X) :
    scan w.mid (a.repeatHub F w x).toCell = (a.repeatPane F w x).toCell := by
  simp only [repeatHub, repeatPane, Pod.echo_cell]
  exact scan_repeat ..

lemma scan_strip {x y : F.H (a.hub w X)} {L} (h : Strip x y L) :
    Strip (scan w.mid x.toCell) (scan w.mid y.toCell) L := by
  constructor <;> rw [← scan_shift, ← Zone.toCell_shift]
  · exact scan_mono _ (Zone.toCell_le .. |>.mpr h.1)
  · exact scan_mono _ (Zone.toCell_le .. |>.mpr h.2)

lemma facts (h : a.FourierArray F w ω θ f o.A)
    (hn : Cheap F.W.toPace w.all) (hd : Cheap F.W.toPace a.array)
    (hs : ∀ t, Strip (f t) o.G o.L) (ht : Strip o.D o.G o.L) : o.Facts := by
  have k := lantern_const (a := a) (w := w) (ω := ω) (θ := θ) o.G
  have ha := h.strip k hn hd hs
  have hb := (lantern_const o.D).strip k hn hd fun _ => ht
  have hi := scan_strip ha
  have hr := scan_strip hb
  simp only [scan_hub] at hi hr
  refine ⟨ha, hb, hi, hr, by rw [two_mul]; exact hi.trans hr.symm, fun v => ?_⟩
  simp only [U, D₀, repeatHub, ref, repeatPane, Pod.echo_cell]
  exact filling w.mid o.A.toCell _ (Zone.toCell_le .. |>.mpr ha.1) _ _

variable (π : ι → Equiv.Perm (Fin a.d))

private abbrev door (F : Pod ι) (a : PrescribedBranch K) (w : Board ι) (X : Reg ι)
    (π : ι → Equiv.Perm (Fin a.d)) : (F.post w.all ◇ F.post a.array ◇ F.post X) ⇝
    (F.post w.all ◇ F.post a.array ◇ F.post X) :=
  idG ⨷ MatrixIso.perm (fun i => (π i).symm) ⨷ idG

private lemma twist_cell (o : Optic F a w X) :
    (o.twist π).A.toCell = run (door F a w X π) o.A.toCell :=
  Zone.toCell_run_ofDoor ..

lemma twist_gauge (o : Optic F a w X) : (o.twist π).gauge = o.gauge := by
  simp only [gauge, I, twist_cell, ref, repeatPane, Pod.echo_cell]
  exact invariant _ o.D.toCell o.A.toCell (fun i => (π i).symm)

/-- As Fan.perm, retaining `ok`. -/
lemma twist_fan (h : a.FourierArray F w ω θ f o.A) :
    Fan (F.ok (X := a.array.prod X))
      (fun l j => (f (a.angLim w F.b.U ω θ l (fun i => π i (j i)))).toCell)
      (o.twist π).A.toCell := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨_, fun l => ⟨(hg l).1.perm (fun i => (π i).symm),
    (hg l).2.pushes ((g l).pushes_run _)⟩, ?_⟩
  rw [twist_cell, door, unturn_right]
  exact h.run_right _

local notation "g" => door F a w X π

open scoped Kronecker
open Classical

omit [OperatorBounds] in
private lemma commutes (s : ∀ i, Set (Fin (w.P * w.m i))) (i) :
    (g).mat i * maskModes s (a.array.prod X) i =
      maskModes s (a.array.prod X) i * (g).mat i := by
  let b := ((π i).symm.pmat ℂ ⊗ₖ (1 : Matrix (X i) (X i) ℂ))
  ext ⟨l,x⟩ ⟨j,y⟩
  rw [maskModes, mul_diagonal, diagonal_mul]
  change ((1 : Matrix (w.all i) (w.all i) ℂ) l j * b x y) * _ =
    _ * ((1 : Matrix (w.all i) (w.all i) ℂ) l j * b x y)
  by_cases h : l = j
  · subst j; rw [mul_comm]
  simp [h]

local notation "V" => Floor F.W (a.hub w X)

private lemma via_merge (x y : V) (s : ∀ i, Set (Fin (w.P * w.m i))) :
    (g).act (x.merge y (maskModes s (a.array.prod X))) =
      ((g).act x).merge ((g).act y) (maskModes s (a.array.prod X)) := by
  refine eq_of_forall_ge_iff fun z => ?_
  simp only [MatrixIso.act, Lat.rescale_self]
  rw [Lat.push_le, Lat.merge_arrow, Lat.merge_le, Lat.push_arrow, Lat.push_le]
  rw [funext (commutes π s)]

private lemma vol_via (x : V) : vol ((g).act x) = vol x := by
  have e (i) : (g).mat i =
      (Pump.branch (n := w.N i) (X := X i) (π i).symm).pmat ℂ := by
    rw [Pump.branch, Equiv.pmat_prodCongr, Equiv.pmat_prodCongr, Equiv.pmat_refl, Equiv.pmat_refl]
  rw [MatrixIso.act, Lat.rescale_self]
  apply Lat.vol_push_unitary <;>
    intro i <;> rw [e, Equiv.pmat_conjTranspose, ← Equiv.pmat_trans] <;> simp

private lemma via_repeat (x : F.H X) (s : ℝ) :
    (g).act (shift (a.repeatHub F w x).toCell s).val =
      (shift (a.repeatHub F w x).toCell s).val := by
  rw [← Cell.run_val, door, repeatHub, Pod.echo_cell, Pod.echo_cell, LatticeAction.run_shift]
  unfold copies
  rw [run_par, run_par, run_id, run_id, ← Cell.base_eq (A := F.post a.array), MatrixIso.run_perm_base]

lemma twist_vol (o : Optic F a w X) (v : Option ℝ) :
    vol ((o.twist π).U v) = vol (o.U v) := by
  rw [← vol_via π (o.U v)]
  cases v <;>
    simp only [U, G₀, D₀, twist_cell, fillMore, fill, via_merge, Cell.run_val]
  · rw [via_repeat]; rfl
  · rw [via_repeat, via_repeat]; rfl

end Optic

omit [OperatorBounds] in
theorem optics : Optics where
  report o _ _ f hn hd h hs ht :=
    { toFacts := Optic.facts h hn hd hs ht
      samples := h
      uniqueness := fun _ hy => hy.unique h hn hd
      reorder := fun π _ =>
        ⟨fun hy => Zone.isometry_toCell.injective (hy.unique (Optic.twist_fan π h) hn hd),
          by rintro rfl; exact Optic.twist_fan π h⟩
      twist_gauge := fun π => o.twist_gauge π
      twist_vol := fun π => o.twist_vol π
      change_root := by
        intro ω' θ' hω hω' ht hf
        obtain ⟨π,hπ⟩ := PrescribedBranch.angLim_reorder _ _ _ hω hω' ht hf
        refine ⟨fun _ => π, ?_⟩
        unfold PrescribedBranch.FourierArray
        rw [← show _ = _ from funext fun l => funext (hπ l)]
        exact Optic.twist_fan _ h }
  perm π := by
    refine ⟨fun o o' => ?_, ?_, fun o p => ?_⟩
    · simp only [Optic.twist, dist_run]
    · apply Isometry.of_dist_eq
      intro x y
      simp only [Optic.swing, dist_run]
    · rw [Optic.twist_cell, Optic.door, scan_run]
      rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
