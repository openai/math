module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Flint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Links
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-! # Transfer earnings across invertible payment links -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT LongBridge Filter
open _root_.CategoryTheory
open scoped Ac

variable [Serre.Available.{0}]
variable {I : Type} {M : Machine I} {p : Lamps M}
variable {a b c d : Batch M.N} {U : UFrame I}
variable {v w x y : Vault p}

theorem wire_seq (U) (p : Lamps M) (f : Tape M a b) (g : Tape M b c) :
    wireMap U p (f.seq g) = wireMap U p f ≫ₐ wireMap U p g := by
  unfold wireMap
  rw [← Fuse.map_seq]
  refine congrArg _ (funext fun i => ?_)
  exact (congrArg (p i).eye.map (f.fire_seq g i)).trans ((p i).eye.map_seq ..)

theorem wire_zero (U) (p : Lamps M) (a b : Batch M.N) :
    wireMap U p (fun _ => 0 : Tape M a b) = 0 := by
  unfold wireMap
  rw [← Fuse.map_zero]
  refine congrArg _ (funext fun i => ?_)
  simp [Tape.map,Machine.fire_zero]

theorem wire_same (p : Lamps M) {f g : Tape M a b} (h : f.Same U g) :
    wireMap U p f = wireMap U p g :=
  (wheel U p).map_congr (h.fire.mono fun i e => congrArg (p i).eye.map e)
theorem earns_zero (U) (v w : Vault p) (a b) :
    v.Earns w U (fun _ => 0 : Tape M a b) := by
  intro k
  rw [wire_zero,Mor.zero_push]
  exact bot_le

theorem flashes_zero (hv : Gleams v U a) (hw : Gleams w U b) :
    v.map w U (fun _ => 0 : Tape M a b) = 0 := by
  have e := flashes hv hw (earns_zero U v w a b)
  rw [wire_zero] at e
  apply (light_sat U (bulbs p)).faithful
  rw [AF.map_zero]
  exact e.unique (Sq.square_zero ..)

theorem spark {f : Tape M a b} {g : Tape M c d} {r : Tape M a c} {s : Tape M b d}
    (hv : Gleams v U a) (hw : Gleams w U b) (hx : Gleams x U c) (hy : Gleams y U d)
    (m : Flint v x U r) (n : Flint w y U s)
    (e : v.Earns w U f) (sq : (r.seq g).Same U (f.seq s)) :
    x.Earns y U g ∧ Links (m.coin hv hx) (n.coin hw hy) (v.map w U f) (x.map y U g) := by
  have h := wire_same p sq
  rw [wire_seq, wire_seq] at h
  have k : x.Earns y U g := by
    intro z
    rw [← m.matchCut, ← Mor.seq_push, h, Mor.seq_push, ← n.matchCut]
    exact (wireMap U p s).push_mono (e z)
  have l := (flashes hv hx m.earns).seq (flashes hx hy k)
  erw [h] at l
  refine ⟨k,?_⟩
  change v.map w U f ≫ₐ w.map y U s = v.map x U r ≫ₐ x.map y U g
  apply (light_sat U (bulbs p)).faithful
  rw [AF.map_seq, AF.map_seq]
  exact ((flashes hv hw e).seq (flashes hw hy n.earns)).unique l

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
