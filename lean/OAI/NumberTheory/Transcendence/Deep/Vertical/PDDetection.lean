module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.Detection
public import OAI.NumberTheory.Transcendence.Deep.Vertical.PDLocal

/-!
# No negative jumps in PD

On two RZ discs consider locally represented PD sections
at a fixed p-power exponent. If multiplying the first by a
Teichmüller representative of X gives the second at probe points,
then both vanish. We prove this by passing to symbols and
applying `Detection.negative`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PX

open Arith.Local Filter Topology Side RZ

variable {p : ℕ} [Fact p.Prime] {L : ℕ∞}

/-- Reduction injectivity for probe inclusion. -/
theorem Probe.red_injective (σ : Probe p) {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (Red.map m σ.int) := by
  rw [injective_iff_map_eq_zero]
  intro a
  obtain ⟨a,rfl⟩ := Red.surj _ _ a
  rw [Red.map_of, Red.zero, Red.zero, natCast_dvd_iff _ _ (Nat.cast_ne_zero.mpr hm),
    natCast_dvd_iff _ _ (Nat.cast_ne_zero.mpr hm), Probe.mem_point,
    map_div₀, map_natCast, mem_integers, Probe.int_apply]
  exact id

theorem Probe.pd_injective (σ : Probe p) (n : ℕ) :
    Function.Injective (PD.map p L n σ.int) :=
  PD.map_injective_of_red _ (σ.red_injective (NeZero.ne _))

namespace Detection

private def comparison {m : ℕ} (x : RZ D) :
    Red m x.ring →+* (modSh m).stalk x :=
  Red.lift (ring.mkMod m x) (by
    rw [← map_natCast (ring.mkMod m x), ring.mkMod_eq_zero]
    exact dvd_refl _)

private theorem comparison_of {m : ℕ} (x : RZ D) (a : x.ring) :
    comparison x (Red.of m _ a) = ring.mkMod m x a := Red.lift_of ..

private theorem comparison_zero {m : ℕ} (x : RZ D) (a : Red m x.ring) :
    comparison x a = 0 ↔ a = 0 := by
  obtain ⟨b,rfl⟩ := Red.surj _ _ a
  erw [comparison_of, ring.mkMod_eq_zero, Red.zero]
  rfl

variable {n i : ℕ} {d : Side}

open Classical in
private def sym (e : Cyclo p D) (i : ℕ) (s : PDFamily p d.disc L n) : Raw (p^n) :=
  fun x ↦ if hx : x ∈ d.disc then
    comparison x (PD.symMod (e.valuationRestriction x.ring) i (s ⟨x,hx⟩)) else 0

private theorem sym_apply (e : Cyclo p D) (i : ℕ) (s : PDFamily p d.disc L n)
    (x) (hx : x ∈ d.disc) :
    sym e i s x = comparison x (PD.symMod (e.valuationRestriction x.ring) i (s ⟨x,hx⟩)) :=
  dite_eq_left hx

private def InFil (s : PDFamily p d.disc L n) (i : ℕ) : Prop :=
  ∀ x : d.disc, s x ∈ PD.fil p x.val.ring L n i

private theorem reg (hi : (i : ℕ∞) < L) (e : Cyclo p D)
    {s : PDFamily p d.disc L n} (hs : PDLocal s) (hf : InFil s i) :
    ∀ x ∈ d.disc, (modSh (p^n)).RegAt x (sym e i s) := by
  intro x hx
  obtain ⟨V,hV,hv,a,ha⟩ := hs.symMod hi e hf ⟨x,hx⟩
  change V ∈ 𝓝[d.disc] x at hv
  rw [d.isOpen_disc.nhdsWithin_eq hx] at hv
  apply (rat_regAt (p^n) (a.property x (mem_of_mem_nhds hv))).congr
  filter_upwards [hv] with y hy
  rw [rat_apply _ (a.property y hy), sym_apply _ _ _ y (hV hy),
    ha ⟨y,hV hy⟩ hy, comparison_of]
  rfl

private theorem gain (hi : (i : ℕ∞) < L) (e : Cyclo p D)
    {s : PDFamily p d.disc L n} (hf : InFil s i)
    (hz : ∀ x ∈ d.disc, sym e i s x = 0) : InFil s (i+1) := by
  rintro ⟨x,hx⟩
  specialize hz x hx
  rw [sym_apply _ _ _ x hx, comparison_zero] at hz
  exact (PD.symMod_zero _ hi (hf ⟨x,hx⟩)).mp hz

private theorem gain_end (hi : L ≤ i)
    {s : PDFamily p d.disc L n} (hf : InFil s i) : InFil s (i+1) := by
  intro x
  have h := hf x
  rw [PD.fil_bot hi, Ideal.mem_bot] at h
  simp [h]

/-- Negative jumps theorem for PD sections. -/
theorem negativePD (H : RZ.Elementary)
    {s : PDFamily p left.disc L n} {t : PDFamily p right.disc L n}
    (hs : PDLocal s) (ht : PDLocal t)
    (hL : 0 < L) (h : ∀ σ : Probe p, ∃ c : PD p σ.point.ring L n,
      PD.θmod hL n c = Red.of (p^n) _ ⟨Xd, left.probe_mem σ⟩ ∧
      c * s ⟨σ.point,left.probe_mem σ⟩ = t ⟨σ.point,right.probe_mem σ⟩) :
    s = 0 ∧ t = 0 := by
  obtain ⟨e⟩ := ((IsAIC.iff_isAlgClosed D).mpr inferInstance).cyclo p
  suffices hf : ∀ i, InFil s i ∧ InFil t i from
    ⟨funext (fun x ↦ PD.sep fun i ↦ (hf i).1 x),
     funext (fun x ↦ PD.sep fun i ↦ (hf i).2 x)⟩
  intro i
  induction i with
  | zero => simp [InFil, PD.fil_zero]
  | succ i ih =>
    rcases le_or_gt L i with hi|hi
    · exact ⟨gain_end hi ih.1, gain_end hi ih.2⟩
    refine And.imp (gain hi e ih.1) (gain hi e ih.2)
      (negative H n _ _ (reg hi e hs ih.1) (reg hi e ht ih.2) (fun σ ↦ ?_))
    obtain ⟨c,hc,hcs⟩ := h σ
    rw [sym_apply _ _ _ _ (left.probe_mem σ), sym_apply _ _ _ _ (right.probe_mem σ), ← hcs,
      PD.symMod_mul_left _ hi _ (ih.1 ⟨σ.point,left.probe_mem σ⟩), hc, map_mul, comparison_of]
    rw [rat_apply _ (left.mem_disc.mp (left.probe_mem σ))]
    rfl

end Detection

end OAI.NumberTheory.Transcendence.Deep.PX
