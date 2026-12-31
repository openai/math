module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten.Slat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Film
import OAI.NumberTheory.Langlands.StepRegular

/-! Short multiplexing at each battens coordinate. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten

open ArithmeticShtukas.Pulse Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

@[expose]
def strip (b : S.Batten) : FilmStrip S.Main S.split where
  Λ := b.Λ
  lo := b.lo
  hi := b.hi
  lines := fun u => lines (b.basis u)
  C := fun u => coord (b.basis u)
  power := b.power

variable {b : S.Batten}

lemma strip_valid (hb : b.Step) : b.strip.Valid where
  lines_step := hb.1.map lines
  C_step := hb.1.map coord
  power_step := hb.2
  row _ _ i j := (row_lines _ i j).symm

variable {p : Nat.Primes} {l : S.Scope p} {P : PlaceTower}

lemma Reads.strip_good {t} (hp : S.Pristine p) (h : b.Reads l t) :
    b.strip.Good l.v where
  unram := hp.unram _
  lat := h.integral
  span := h.span
  C _ _ := same_coord hp _ _
  lines _ _ _ := same_coord hp _ _

lemma strip_frame (hl : l.τ = P.cast S.split l.v) (X : P.Lens S.split l.v) (u) :
    b.strip.frame X u = b.frame l u := by
  unfold FilmStrip.frame frame
  simp only [FilmStrip.strip, strip, fr_coord _ X hl, inv_inv]

lemma strip_path (hl : l.τ = P.cast S.split l.v) (X : P.Lens S.split l.v) :
    b.strip.path X = (b.traj l).M := by
  funext u
  unfold FilmStrip.path
  simp only [strip_frame hl X]
  rfl

lemma frame_step (h : b.Step) : Langlands.Step (b.frame l) := by
  refine (StepOn.mem_Ioc b.lo b.hi).split ?_ ?_
  · rw [Set.univ_inter]
    refine (h.1.pair h.2).of_fiber ?_
    intro u hu v hv e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    rw [frame, frame, ite_eq_left hu, ite_eq_left hv, e₁, e₂]
  · refine (StepOn.const 1).congr fun u hu => ?_
    rw [frame, ite_eq_right hu.2]

lemma traj_step (h : b.Step) : StepOn (b.traj l).M (slit p) := by
  let n := after p b.lo
  let I := n '' slit p
  have hn := step_after p b.lo
  have : Fintype I := hn.finite_image.fintype
  have hf : StepOn (fun u (j : I) => b.frame l (u + j.val * (logP p : ℝ))) (slit p) :=
    .pi fun _ => (frame_step h).comp_add_const _ (fun _ _ => trivial)
  refine (hn.pair hf).of_fiber ?_
  intro u hu v hv e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  simp only [traj, ← e₁]
  exact congrArg _ (congrFun e₂ ⟨_, u, hu, rfl⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten
