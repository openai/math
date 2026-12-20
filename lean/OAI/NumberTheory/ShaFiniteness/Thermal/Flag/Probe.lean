module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Change
public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Factor
public import OAI.NumberTheory.ShaFiniteness.Thermal.Interface
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
## Moving a probe into its register
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Input
open OAI.NumberTheory.HeckeWeil.AR

universe u
variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L] (D : Input p ι L)

/-- Cuts supported on the abstract probe. -/
def base : CompleteSublattice L :=
  ⨅ j, (D.S.lattice {j}).comap (D.copy j).toOrderIso

lemma base_iff {U} : U ∈ D.base ↔ ∀ j, D.copy j U ∈ D.S.lattice {j} :=
  CompleteSublattice.Family.mem_iInf

lemma copy_on_base {U} (h : U ∈ D.base) (j) : D.copy j U ∈ D.S.lattice {j} :=
  D.base_iff.mp h j

def send (j : ℕ) : F L → F L := pushF (D.copy j)

section
variable (j : ℕ)

lemma cut_send (x t) : cut (D.send j x) t = D.copy j (cut x t) :=
  Push.cut_push (Y := F L) (X := F L) (D.copy j).toPush x t

lemma send_zero : D.send j 0 = 0 :=
  Push.push_zero (X := F L) (Y := F L) (D.copy j).toPush

lemma send_anchor (r) : D.send j (anchor r) = anchor r :=
  Push.push_anchor (X := F L) (Y := F L) (D.copy j).toPush r

lemma send_dil (r x) : D.send j (dil r x) = dil r (D.send j x) :=
  Push.push_dil (X := F L) (Y := F L) (D.copy j).toPush r x

lemma send_shift (x r) : D.send j (shift x r) = shift (D.send j x) r :=
  Push.push_shift (X := F L) (Y := F L) (D.copy j).toPush x r

lemma send_ind (U) : D.send j (indic U) = indic (D.copy j U) :=
  Push.push_ind (X := F L) (Y := F L) (D.copy j).toPush U

lemma send_mono : Monotone (D.send j) :=
  Push.push_mono (X := F L) (Y := F L) (D.copy j).toPush

lemma pair_send (x y) : pair (D.send j x) (D.send j y) = pair x y :=
  (Embed.pair_push (X := F L) (Y := F L) (D.copy j).embed x y).trans (one_mul _)

lemma send_on {x : F L} (h : Lives D.base x) : D.S.On {j} (D.send j x) := by
  intro t
  rw [cut_send]
  exact D.copy_on_base (h t) j

variable {x : F L}

lemma send_bound {a b} (h : InCap a b x) : InCap a b (D.send j x) := by
  have hl := D.send_mono j h.1
  have hu := D.send_mono j h.2
  rw [send_anchor] at hl hu
  exact ⟨hl,hu⟩

lemma send_cap (h : Capped x) : Capped (D.send j x) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,D.send_bound j h⟩

lemma send_heat (a : ℝ) (h : Capped x) : D.send j (heat a x) = heat a (D.send j x) := by
  refine cut_ext (fun t => ?_)
  unfold heat
  rw [cut_send, cut_rescore (heatFn_mono a) h,
      cut_rescore (heatFn_mono a) (D.send_cap j h)]
  simp_rw [cut_send, map_iInf]

lemma mass_send (a : ℝ) (h : Capped x) (U) :
    mass a (D.send j x) (D.copy j U) = mass a x U := by
  unfold mass pot
  rw [← send_ind, ← D.send_heat j a h, pair_send]

end

lemma probe_lives (l) : Lives D.base (D.probe l) := by
  intro t
  refine D.base_iff.mpr (fun j => ?_)
  rw [← cut_send]
  exact D.copy_on j l t

lemma probe_bound (l) : InCap (-M p) (M p) (D.probe l) := D.bounded l

lemma probe_cap (l) : Capped (D.probe l) := (D.bounded l).capped

/-- The lab used for a fresh increment. -/
def reg (j : ℕ) : Lab p ι L where
  x l := D.send j (D.probe l)
  cap l := D.send_cap j (D.probe_cap l)

lemma reg_bound (j l) : InCap (-M p) (M p) ((D.reg j).x l) :=
  D.send_bound j (D.probe_bound l)

def box (k : ℕ) : CompleteSublattice L := D.S.lattice (Set.Iio k)

lemma box_mono : Monotone D.box := fun _ _ h => D.S.mono (Set.Iio_subset_Iio h)

lemma single_box {j k : ℕ} (h : j < k) : D.S.lattice {j} ≤ D.box k :=
  D.S.mono (Set.singleton_subset_iff.mpr h)

lemma reg_supported {j k : ℕ} (h : j < k) : (D.reg j).Supported (D.box k) :=
  fun l => Lives.mono (D.single_box h) (D.copy_on j l)

end OAI.NumberTheory.ShaFiniteness.Thermal.Input
