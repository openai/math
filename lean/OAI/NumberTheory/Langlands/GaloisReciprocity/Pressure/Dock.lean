module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Packed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.RentAPI

/-!
# Marked occupancy subgroup and rent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}
open _root_.Finset

def moor (K : LExt p) (M : Mark S) : Subgroup K.G := (M.J p).map K.proj
abbrev slip (K : LExt p) (M : Mark S) := moor K M ⊓ K.tail 1

def Admits (K : LExt p) (M : Mark S) : Prop :=
  AbsGal.inertia ℚ_[p.val] ⊓ K.proj.ker ≤ M.J p

lemma admits {M : Mark S} (hm : M.Basic) (h : F.U ≤ M.N) (α : Localizer p) :
    Admits (basin F α) M := by
  intro w hw
  refine (hm.mem_J p α w).mpr ⟨hw.1,h (F.proj_eq_one.mp ?_)⟩
  change F.localProj α w = 1
  rw [← local_eq, MonoidHom.mem_ker.mp hw.2, map_one]

variable {K : LExt p} {M : Mark S}

lemma moor_le [LExt.Theory p] : moor K M ≤ K.tail 0 := by
  rw [← LExt.proj_cut,cut_zero]
  exact Subgroup.map_mono (M.J_le _)


lemma contact_outer [LExt.Theory p] {g : K.G} (hm : g ∈ moor K M) (hs : g ∉ slip K M) :
    K.contact g = K.ht 1 :=
  (K.cap_outside zero_le_one (fun e => hs ⟨hm,e⟩)).symm.trans
    (cap_one_eq _ (moor_le hm))

lemma keel_sum [Fintype K.G] (L : Subgroup K.G) :
    keel K L = ∑ g, if g ∈ L then K.contact g else 0 := by
  rw [keel,finsum_eq_sum_of_fintype,← sum_filter]
  symm
  exact sum_subtype _ (by simp) _

lemma terminal_sum [Fintype K.G] (L : Subgroup K.G) :
    K.ht 1 * Nat.card L = ∑ g : K.G, if g ∈ L then K.ht 1 else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]

namespace Admits

variable (h : Admits K M)
include h

lemma controls {w} (hw : w ∈ AbsGal.inertia ℚ_[p.val])
    (he : K.proj w ∈ moor K M) : w ∈ M.J p := by
  obtain ⟨s,hs,hg⟩ := he
  have : w * s⁻¹ ∈ M.J p := h
    ⟨(AbsGal.inertia _).mul_mem hw ((AbsGal.inertia _).inv_mem (M.J_le _ hs)), MonoidHom.mem_ker.mpr (by simp [hg])⟩
  simpa using mul_mem this hs


lemma wild_lift [LExt.Theory p] {g} (hg : g ∈ slip K M) :
    ∃ w ∈ M.J p, w ∈ AbsGal.wild _ ∧ K.proj w = g := by
  have ht := hg.2
  rw [← LExt.proj_cut] at ht
  obtain ⟨w,hw,rfl⟩ := ht
  refine ⟨w,h.controls (AbsGal.upperPlus_le_inertia _ _ hw) hg.1,?_,rfl⟩
  rw [cut,sub_self] at hw; exact hw

variable [RentAPI]

lemma frac : M.fraction p = K.ht 1 * Nat.card (moor K M) := by
  let := Fintype.ofFinite K.G
  rw [(RentAPI.formulas M p K h).2]
  change (Nat.card (moor K M) : ℝ) / _ = _
  rw [LExt.ht,Ram.height_one]
  ring

lemma exterior [Fintype K.G] :
    M.exterior p = ∑ g, if g ∉ moor K M then K.contact g else 0 := by
  rw [(RentAPI.formulas M p K h).1]
  rw [← sum_filter]
  exact sum_congr (by ext; simp [moor]) (fun _ _ => rfl)

lemma rate [LExt.Theory p] :
    dock K (slip K M) 1 = M.exterior p + M.fraction p := by
  let := Fintype.ofFinite K.G
  rw [dock,keel_sum,LExt.diff,finsum_eq_sum_of_fintype,h.exterior,h.frac,
    terminal_sum,terminal_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases hs : g ∈ slip K M
  · simp [hs,show g ∈ moor K M from hs.1]
  by_cases hm : g ∈ moor K M
  · simp [hm,hs,contact_outer hm hs]
  · simp [hm,hs]

lemma paid [LExt.Theory p] :
    dock K (slip K M) 1 = M.rent p + M.fraction p * (M.l:ℝ)⁻¹ := by
  rw [h.rate, Mark.rent]
  ring

end Admits

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
