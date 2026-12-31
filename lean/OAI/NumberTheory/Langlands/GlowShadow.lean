module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.LampStrip
public import OAI.NumberTheory.Langlands.BlochKato.World.Data.ShadowLaw
public import OAI.NumberTheory.Langlands.BlochKato.World.Spec
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Glow

/-!
# Lamp labels in a shadow

Take horizontal width one, i.e., compress to a single predicate.
Read a shadow label as an arithmetic lattice at the prime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet in
theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.tensor_eq_inf_subunit
    {S : PP Mat} {X Y : Cut S} (h : X ≤ Cut.unit) (k : Y ≤ Cut.unit) :
    X ⊗ᵤ Y = X ⊓ Y := by
  apply le_antisymm (le_inf (Cut.tensor_le_of_le_unit k _)
    ((Cut.tensor_mono h le_rfl).trans (Cut.unit_tensor _).le))
  intro x hx
  have y : x ∈ Cut.unit ⊗ᵤ Y := (Cut.unit_tensor Y).symm ▸ hx.2
  exact (Cut.mem_tensor_of_le_unit k).mpr ⟨hx.1, ((Cut.mem_tensor_of_le_unit k).mp y).2⟩

namespace World.Data

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  {T : Surface (C.G k)}

variable (b : W.Data T)
variable (p : Nat.Primes) (P : Pack) (H : ℝ)

local notation "M" => W.mega
local notation "X" => Cut W.mega.space
local notation "w" => W.mega.window (W.spec p) 0 H

abbrev looks :=
  Spines.Shadow W.stage P Cut.unit (w)
    (fun h => b.ambient.solid p h P.chart)
    (fun h => W.mega.floor (W.spec p) 0 H h Cut.unit)

structure ReadsLamp (Z : X) (y : (W.locality p).Lat W.mega.hub) : Prop where
  range : y.Between 0 H
  shadow : b.looks p P H Z (W.mega.lamp _ 0 H y)

namespace ReadsLamp

variable {b p P H} {Z Z' : Cut W.mega.space}
  {y y' : (W.locality p).Lat W.mega.hub}

theorem rank_le (l : b.ShadowLaw) (h : b.ReadsLamp p P H Z y) (hp : H < P.size) :
    rk y ≤ Z.rk := by
  have d : Apart (Cut.unit : X) P.wire := by
    apply Apart.symm
    exact (supported_wire _).apart (by intro g _; simp)
  have q := (l p P h.range.le hp Cut.unit (by simp) d).rank h.shadow
  rwa [W.mega.rk_lamp h.range, sub_zero] at q

theorem sup (h : b.ReadsLamp p P H Z y) (h' : b.ReadsLamp p P H Z' y') :
    b.ReadsLamp p P H (Z ⊔ Z') (y ⊔ y') :=
  ⟨h.range.sup h'.range, by rw [W.mega.lamp_sup h.range h'.range]; exact h.shadow.sup h'.shadow⟩

theorem inf (h : b.ReadsLamp p P H Z y) (h' : b.ReadsLamp p P H Z' y') :
    b.ReadsLamp p P H (Z ⊓ Z') (y ⊓ y') :=
  ⟨h.range.inf h'.range, by rw [W.mega.lamp_inf h.range h'.range]; exact h.shadow.inf h'.shadow⟩

theorem of_looks (a : W.mega.space.pred Mat.one) {t : ℝ}
    (ht : 0 ≤ t) (le : t ≤ H)
    (j : b.looks p P H Z ((w).cut (.place (.single 0) a))) :
    b.ReadsLamp p P H (Z ⊓ b.ambient.solid p t P.chart)
      ((W.spec p).strip 0 t W.mega.hub (W.mega.repCut a)) := by
  refine ⟨(W.mega.strip_between (W.spec p) a ht).widen le_rfl le, ?_⟩
  rw [← W.mega.window_low _ a ht le]
  apply j.inf
  rw [← Cut.unit_tensor (b.ambient.solid p t P.chart)]
  refine Spines.Shadow.depth ht ?_
  rw [W.mega.window_scale]
  unfold Arith.width
  simpa using le.trans (le_max_left H 0)

theorem modular (l : b.ShadowLaw)
    (h : b.ReadsLamp p P H Z y) (h' : b.ReadsLamp p P H Z' y')
    (e : rk y = Z.rk) (hp : H < P.size) :
    rk (y ⊓ y') ∈ Set.Icc ((Z ⊓ Z').rk - (Z'.rk - rk y')) (Z ⊓ Z').rk ∧
    rk (y ⊔ y') ∈ Set.Icc ((Z ⊔ Z').rk - (Z'.rk - rk y')) (Z ⊔ Z').rk := by
  have u := (h.inf h').rank_le l hp
  have v := (h.sup h').rank_le l hp
  have d := Cut.rk_sup_add_rk_inf Z Z'
  have f := rk_sup_add_rk_inf y y'
  exact ⟨⟨by linarith,u⟩,⟨by linarith,v⟩⟩

theorem tight (l : b.ShadowLaw)
    (h : b.ReadsLamp p P H Z y) (h' : b.ReadsLamp p P H Z' y')
    (e : rk y = Z.rk) (e' : rk y' = Z'.rk) (hp : H < P.size) :
    rk (y ⊓ y') = (Z ⊓ Z').rk ∧ rk (y ⊔ y') = (Z ⊔ Z').rk := by
  simpa [e'] using h.modular l h' e hp

private theorem match_j (h : b.ReadsLamp p P H Z y)
    (a : W.mega.space.pred Mat.one) :
    W.mega.J (W.spec p) y (.place (.single 0) a) =
    rk (y ⊓ (W.spec p).strip 0 H _ (W.mega.repCut a)) := by
  have st := W.mega.strip_between (W.spec p) a h.range.le
  rw [W.mega.J_glow _ h.range, Mega.glow, ← W.mega.lamp_strip,
    Cut.tensor_eq_inf_subunit W.mega.lamp_le_unit W.mega.lamp_le_unit, inf_comm,
    ← W.mega.lamp_inf h.range st, W.mega.rk_lamp (h.range.inf st), sub_zero, zero_mul, add_zero]

theorem overlap (l : b.ShadowLaw) (h : b.ReadsLamp p P H Z y)
    (e : rk y = Z.rk) (cap : Z ≤ b.ambient.solid p H P.chart)
    (a : W.mega.space.pred Mat.one)
    (j : b.looks p P H Z' ((w).cut (.place (.single 0) a))) (hp : H < P.size) :
    (Z ⊓ Z').rk - W.mega.J (W.spec p) y (.place (.single 0) a) ∈
    Set.Icc 0 ((Z' ⊓ b.ambient.solid p H P.chart).rk - H * W.mega.space.len a) := by
  have hi := (h.modular l (of_looks a h.range.le le_rfl j) e hp).1
  rw [← inf_assoc, inf_of_le_left (inf_le_left.trans cap)] at hi
  rw [match_j h]
  have u := W.mega.rk_lamp (W.mega.strip_between (W.spec p) a h.range.le)
  rw [W.mega.lamp_strip, Obs.rk_cut, W.mega.window_scale, Cut.rk_place, Arith.width,
    sub_zero, max_eq_left h.range.le, sub_zero] at u
  rw [u]
  exact ⟨sub_nonneg.mpr hi.2, sub_le_comm.mpr hi.1⟩

end ReadsLamp
end World.Data
end OAI.NumberTheory.Langlands.BlochKato
