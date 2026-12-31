module

public import OAI.NumberTheory.Langlands.ChipGlass
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowBasic
public import Mathlib.NumberTheory.Padics.RingHoms
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Specialization to ordinary outputs. The row map here just applies coefficients modulo p^m. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof

open EN
open scoped Ac
set_option autoImplicit false

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
local notation "S" => G.socket
local notation "C" => G.socket.cell

variable {p : ℕ} [Fact p.Prime]
  {T R m k : Type} [Finite T] [AddCommGroup T] [CommRing R]
  [Fintype m] [Fintype k]

def coeffWord (l : ℕ) (t : ℤ_[p]) : T →+ T :=
  (PadicInt.toZModPow l t).val • AddMonoidHom.id T

def ordinary (l : ℕ) (F : Matrix m k ℤ_[p]) : (k → T) →+ (m → T) where
  toFun y i := ∑ j, coeffWord l (F i j) (y j)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

variable [DecidableEq m]

omit [Env] [Finite T] in
private lemma ordinary_eq (l : ℕ) (F : Matrix m k ℤ_[p]) :
    ordinary (T:=T) l F = ∑ i, ∑ j, (AddMonoidHom.single (fun _ => T) i).comp
      ((coeffWord l (F i j)).comp (Pi.evalAddMonoidHom _ j)) := by
  ext y i
  simp [ordinary, Pi.single_apply]

omit [Env] in
private lemma residue {X : Type*} [Ring X] (r : ℤ_[p] →+* X)
    {l} (kill : (p : X)^l = 0) (t : ℤ_[p]) : r t = (PadicInt.toZModPow l t).val := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let n := (PadicInt.toZModPow l t).val
  have h : t - n ∈ RingHom.ker (PadicInt.toZModPow l) := by
    simp [RingHom.mem_ker, n]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨z,hz⟩ := h
  apply_fun r at hz
  change r t = n
  simpa [kill, sub_eq_zero] using hz

local notation "E" => G.socket.W.eval

theorem cast_eq {v : R → Mor (C T) (C T)} {h} (hv : ActFits v h)
    {l : ℕ} (kill : ∀ x : T, p^l • x = 0)
    (a : ℤ_[p] →+* R) (F : Matrix m k ℤ_[p]) :
    (E h).map (tray v (F.map a)) = (S).castAt h (ordinary l F) := by
  obtain ⟨r,hr⟩ := hv
  have nat (n : ℕ) : (E h).map ((S).castMap (n • AddMonoidHom.id T)) = n := by
    rw [map_nsmul, Socket.castMap_id, ← Mor.natCast_def, ← AF.endHom_apply, map_natCast]
  have pk : (p : Mor (E h (C T)) (E h (C T))) ^ l = 0 := by
    rw [← Nat.cast_pow, ← nat,
      show p^l • AddMonoidHom.id T = 0 from AddMonoidHom.ext kill, map_zero, AF.map_zero]
  have agree (t : ℤ_[p]) : (E h).map (v (a t)) = (E h).map ((S).castMap (coeffWord l t)) := by
    rw [hr, coeffWord, nat]
    exact residue (r.comp a) pk t
  simp only [Socket.castAt, ordinary_eq, tray, Matrix.map_apply, map_sum, Socket.castMap_comp,
    AF.map_sum, AF.map_seq, agree]

open MT

theorem pulls_ordinary {v : R → Mor (C T) (C T)} {h} (hv : ActFits v h) (hh : 0 ≤ h)
    {l : ℕ} (kill : ∀ x : T, p^l • x = 0)
    (a : ℤ_[p] →+* R) (F : Matrix m k ℤ_[p]) :
    Pulls (beam (tray v (F.map a)) h)
      (Em.c G (labOf (m → T)) h)
      (fun y i ↦ ∑ j, (PadicInt.toZModPow l (F i j)).val • y j) := by
  have eq : (fun (y : k → T) i ↦ ∑ j, (PadicInt.toZModPow l (F i j)).val • y j) =
      (ordinary l F : (k → T) → (m → T)) := by
    funext y i
    simp [ordinary, coeffWord]
  have top := (S).scan_top h (m → T)
  rw [max_eq_right hh] at top
  rw [eq, beam, ray, cast_eq hv kill a F, ← top, Socket.pulls_scan, Mor.push_top]

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof
