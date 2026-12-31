module

public import OAI.RepresentationTheory.Langlands.SCusp.Frequency
public import OAI.RepresentationTheory.Langlands.SCusp.Discord
public import OAI.NumberTheory.Langlands.AddCharacter.Conductor
public import OAI.RepresentationTheory.Langlands.SCusp.Gloss
import OAI.NumberTheory.Langlands.ConductorBasic
import OAI.RepresentationTheory.Langlands.SCusp.Shed

/-!
# Matching weighted symbols to the determinant probe
-/

public noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

private lemma eq_radius (i : ℤ) : ordRadius K i = radius K i := by
  simp [ordRadius_coe, radius_int, key]

lemma exists_tunes {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    ∃ p : Pulse (resField K), Tunes p (fun x => ψ x) (-ψ.conductor - 1) ∧
      (∀ a, ‖p.ψ a‖ = 1) := by
  let i := -ψ.conductor - 1
  choose f hf using Foil.lift (K := K) i
  have eq (x a) (h : Foil i x a) : ψ x = ψ (f a) := by
    rw [← div_eq_one, ← ψ.map_sub]
    apply AddCharacter.eq_one_of_mem_ordBall
    by_cases hne : x - f a = 0
    · rw [hne]; exact (ordBall K _).zero_mem
    rw [mem_ordBall_iff_ordInt hne]
    have h₁ := (h.sub (hf a)).zero_iff.mp (sub_self _)
    rw [← eq_radius, ← ordRadius_ord, (ordRadius_strictAnti K).lt_iff_gt, ← coe_ordInt hne,
      WithTop.coe_lt_coe] at h₁
    omega
  refine ⟨⟨fun a => ψ (f a), ?_, ?_, ?_⟩,
    fun x a h => congrArg _ (eq x a h), fun a => Circle.norm_coe _⟩
  · simp [← eq 0 _ Foil.zero]
  · intro a b
    rw [← eq _ _ ((hf a).add (hf b)), ψ.map_add, Circle.coe_mul]
  · by_contra! nt
    have bad : -i ≤ ψ.conductor := by
      rw [← AddCharacter.forall_ordBall hψ]
      intro x hx
      rw [mem_ordBall_iff_norm, eq_radius] at hx
      obtain ⟨a,ha⟩ := Foil.exists_of_le hx
      rw [eq x a ha]
      exact Circle.ext (nt a)
    omega

open _root_.Topology Filter

private lemma tiny (w : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ B in 𝓝 (0 : M (Fin n) K), Film w w t B 0 := by
  simp only [stricter_iff, eventually_all]
  intro i j
  refine (isOpen_lt ?_ continuous_const).mem_nhds ?_
  · fun_prop
  · simpa using radius_pos K (cost w w t i j)

/-- Positive-depth conductor via the determinant probe. -/
lemma Occurs.conductor_eq [Frequency K] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {p : Pulse (resField K)} {c : ℤ} (hp : Tunes p (fun x => ψ x) c)
    {σ : UPCusp K} (hr : 1 < σ.rank) {w : Fin σ.rank → ℝ} {t : ℝ} (ht : 0 < t)
    {Y} (ho : Occurs σ.toIrr.rep p w t Y) (hd : Y.det ≠ 0) :
    (conductor ψ σ : ℝ) = σ.rank * (t - c) := by
  let L : AddSubgroup (M (Fin σ.rank) K) :=
    { carrier := {B | Clears w w t B}
      zero_mem' := Film.zero.clears
      add_mem' := by rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩; exact (ha.add hb).clears
      neg_mem' := by rintro _ ⟨a,ha⟩; exact ha.neg.clears }
  have : CompactSpace L := isCompact_iff_compactSpace.mp (compact_clears w w t)
  let H : Subgroup (MGL σ.rank K) :=
    { carrier := {g | ∃ a, Leap w t g a}
      one_mem' := ⟨0,Leap.one⟩
      mul_mem' := by rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨_,ha.mul ht hb⟩
      inv_mem' := by rintro _ ⟨a,ha⟩; exact ⟨_,ha.inv ht⟩ }
  have op : IsOpen (H : Set (MGL σ.rank K)) := by
    have : Tendsto (fun g : MGL σ.rank K => g.val - 1) (𝓝 1) (𝓝 0) := by
      simpa using! (Units.continuous_val.sub (continuous_const (y := 1))).tendsto (1 : MGL σ.rank K)
    exact H.isOpen_of_mem_nhds ((this.eventually (tiny w t)).mono fun _ h => ⟨0,h⟩)
  have cp : IsCompact (H : Set (MGL σ.rank K)) := by
    apply (compact_shed w).of_isClosed_subset (H.isClosed_of_isOpen op)
    rintro x ⟨a,ha⟩
    exact ⟨(ha.principal ht).clears,((ha.inv ht).principal ht).clears⟩
  choose sym hs using (show ∀ x : L, Clears w w t x.val from Subtype.prop)
  let χ : AddChar L ℂ :=
    { toFun := fun x => flick p Y (sym x)
      map_zero_eq_one' := by
        rw [(hs 0).unique Film.zero, flick_zero]
      map_add_eq_mul' := fun x y => by
        rw [(hs _).unique ((hs x).add (hs y)), flick_add] }
  have lc : IsLocallyConstant χ := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have : Tendsto (fun y : L => y.val - x.val) (𝓝 x) (𝓝 0) := by
      simpa using! (continuous_subtype_val.sub (continuous_const (y := x.val))).tendsto x
    filter_upwards [this.eventually (tiny w t)] with y hy
    exact congrArg (flick p Y) (sub_eq_zero.mp (((hs y).sub (hs x)).unique hy))
  let f : L →ₜ+ M (Fin σ.rank) K := ⟨L.subtype, continuous_subtype_val⟩
  have hi (x) : ∃ g ∈ H, g.val = 1 + f x := by
    obtain ⟨g,hg⟩ := Leap.realize ht (hs x)
    refine ⟨g, ⟨sym x, ?_⟩, by change g.val = 1 + x.val; rw [← hg, add_sub_cancel]⟩
    rw [Leap,hg]; exact hs x
  have he : ∀ g ∈ H, ∃ x, g.val = 1 + f x :=
    fun g hg => ⟨⟨g.val - 1,hg⟩,(add_sub_cancel ..).symm⟩
  obtain ⟨hy,v,hv,hR⟩ := ho
  obtain ⟨Z,hZ,fr⟩ := Frequency.detect hψ σ hr H cp op f hi he χ lc v hv (by
    intro x g hg
    apply hR (a := sym x)
    rw [Leap,hg,add_sub_cancel_left]
    exact hs x)
  have hfilm := hp.reflect hy (A := Z) (by
    intro B a h
    let x : L := ⟨B,h.clears⟩
    rw [Matrix.trace_mul_comm, ← (hs x).unique h]
    exact (fr x).symm)
  have eq := hfilm.det.sharp hd
  rw [← ordRadius_ord, hZ, eq_radius, (radius_anti K).injective.eq_iff,
    Fintype.card_fin, Int.cast_neg] at eq
  linarith

end OAI.RepresentationTheory.Langlands.SCusp
