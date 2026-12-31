module

public import OAI.RepresentationTheory.Langlands.SCusp.Chirp
public import OAI.RepresentationTheory.Langlands.SCusp.DepthZeroTwist
import OAI.RepresentationTheory.Langlands.SCusp.SlopeCartan
import OAI.RepresentationTheory.Langlands.SCusp.Occurs.ShiftTone
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.MGL.Congruence
import OAI.Topology.Langlands.TotallyDisconnected

/-!
# The positive-depth conductor and selftwist

Follows 06 (especially §loc:selftwist); we need no comparison with
Godement–Jacquet nor depth-zero conductor bounds. If any unitary twist has
depth zero we already have a selftwist there by depth-zero theory, thus one
also here. Otherwise the positive-depth conductor identity always applies,
so at a twist-minimal representation our depth is minimal as well.
-/

public noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

lemma has_depth (σ : UPCusp K) : ∃ t, Bottom σ.rep t := by
  have := σ.irred.nontrivial
  obtain ⟨_,h⟩ := exists_ne (0 : σ.rep)
  exact exists_bottom h

variable {σ : UPCusp K} {ψ : AddCharacter K} {p : Pulse (resField K)} {t : ℝ}

lemma Occurs.det_ne (ht : 0 < t) (hb : Bottom σ.rep t)
    {w Y} (ho : Occurs σ.rep p w t Y) : Y.det ≠ 0 :=
  (ho.joint σ.unitary (hollow_cusp σ.cuspidal) ht).det_ne ho.1 (ho.not_nil ht hb)

/-- Positive-depth conductor identity. -/
lemma depth_conductor [Frequency K] (hψ : ψ ≠ 1) (hr : 1 < σ.rank)
    (ht : 0 < t) (hb : Bottom σ.rep t) :
    (conductor ψ σ : ℝ) = σ.rank * (t + 1 + ψ.conductor) := by
  obtain ⟨w,hw⟩ := hb.attains
  obtain ⟨p,hp,_⟩ := exists_tunes hψ
  obtain ⟨Y,hY⟩ := hw.occurs p ht
  rw [hY.conductor_eq hψ hp hr ht (hY.det_ne ht hb)]
  push_cast
  ring

private lemma pos [DepthZero] (hr : 1 < σ.rank) (hb : Bottom σ.rep t)
    (h : ¬ HasTwist σ) : 0 < t := by
  rcases hb.nonneg.eq_or_lt with rfl | ht
  · obtain ⟨w,hw⟩ := hb.attains
    have flat : Lands σ.rep 0 0 := by simpa using Lands.flat 0 (by simpa using hw)
    obtain ⟨v,hv,hfix⟩ := flat
    refine (h (.of_depth_zero σ hr v ?_ hv)).elim
    intro g hg
    apply hfix
    rw [Leap, stricter_iff]
    intro i j
    simp only [cost, Pi.zero_apply, sub_zero, add_zero, radius_zero, ← ord_pos]
    exact lt_of_lt_of_le (by simp) ((mem_congrK_pos zero_lt_one).mp hg i j)
  · exact ht

lemma HasTwist.untwist {χ : LocalChar K} (hχ : χ.IsUnitary) :
    HasTwist (σ.twist χ) → HasTwist σ := by
  rintro ⟨η,hu,hun,hne,he⟩
  refine ⟨η,hu,hun,hne,?_⟩
  rw [σ.twist_twist hχ hu, mul_comm, ← σ.twist_twist hu hχ] at he
  have := congrArg (UPCusp.twist · χ⁻¹) he
  simpa [UPCusp.twist_twist _ hχ hχ.inv] using this

private lemma carries {π τ : SmRep (MGL n K)} (h : π.IsIso τ)
    {w Y} (ho : Occurs π p w t Y) : Occurs τ p w t Y := by
  obtain ⟨e⟩ := h
  obtain ⟨hy,v,hv,hr⟩ := ho
  refine ⟨hy,e v, ?_, fun g a hg => ?_⟩
  · rw [← map_zero e]; exact e.injective.ne hv
  · rw [← e.comm,hr hg,map_smul]

private lemma rep_twist {χ : LocalChar K} (hχ : χ.IsUnitary) :
    (σ.rep.detTwist χ).IsIso (σ.twist χ).rep := by
  suffices ∀ h : (σ.twist χ).rank = σ.rank,
      ((σ.twist χ).repAt h).IsIso (σ.rep.detTwist χ) from (this rfl).symm
  rw [σ.toIrr_twist hχ]
  intro
  exact σ.repAt_twist rfl χ

variable [DepthZero] [Frequency K]

private lemma minimal_depth (hψ : ψ ≠ 1) (hr : 1 < σ.rank)
    (h : ¬ HasTwist σ) (hb : Bottom σ.rep t)
    {χ : LocalChar K} (hχ : χ.IsUnitary)
    (hmin : conductor ψ σ ≤ conductor ψ (σ.twist χ))
    (hl : Lands (σ.twist χ).rep 0 t) : Bottom (σ.twist χ).rep t := by
  obtain ⟨s,hs⟩ := has_depth (σ.twist χ)
  suffices t ≤ s by rwa [this.antisymm (hs.minimal 0 t hb.nonneg hl)]
  have hr' : 1 < (σ.twist χ).rank := hr
  have le : (conductor ψ σ : ℝ) ≤ conductor ψ (σ.twist χ) := by exact_mod_cast hmin
  rw [depth_conductor hψ hr (pos hr hb h) hb, depth_conductor hψ hr'
    (pos hr' hs (fun hy => h (hy.untwist hχ))) hs, UPCusp.rank_twist] at le
  have hp : (0 : ℝ) < σ.rank := by exact_mod_cast σ.pos
  simpa using (le_of_mul_le_mul_left le hp)

/-- Unramified selftwist lemma. -/
lemma has_twist (hψ : ψ ≠ 1) (hr : 1 < σ.rank)
    (hd : (σ.rank : ℤ) ∣ conductor ψ σ)
    (hmin : ∀ χ : LocalChar K, χ.IsUnitary → conductor ψ σ ≤ conductor ψ (σ.twist χ)) :
    HasTwist σ := by
  by_contra h
  obtain ⟨t,hb⟩ := has_depth σ
  have ht := pos hr hb h
  -- Integral depth since rank divides conductor
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, t = ↑m := by
    obtain ⟨i,hi⟩ := hd
    have hval := depth_conductor hψ hr ht hb
    rw [hi, Int.cast_mul, Int.cast_natCast] at hval
    have hp : (0 : ℝ) < σ.rank := by exact_mod_cast σ.pos
    use i - 1 - ψ.conductor
    push_cast
    linarith [mul_left_cancel₀ hp.ne' hval]
  obtain ⟨p,_,hp⟩ := exists_tunes hψ
  obtain ⟨w,hw⟩ := hb.attains
  obtain ⟨Y,ho⟩ := (hw.flat m).occurs p ht
  have hj := ho.joint σ.unitary (hollow_cusp σ.cuspidal) ht
  -- All shifts occur on twists, still at minimum depth
  have hs (z : resField K) : (Y + z • 1).det ≠ 0 := by
    obtain ⟨χ,hχ,hoχ⟩ := ho.shift_tone ht hp detC (fun _ => rfl) z
    have shift : Occurs (σ.twist χ).rep p 0 m (Y + z • 1) :=
      carries (rep_twist (σ := σ) (χ := χ) hχ) hoχ
    exact shift.det_ne ht (minimal_depth hψ hr h hb hχ (hmin χ hχ) shift.lands)
  -- Divisibility on support
  have : NeZero σ.rank := ⟨σ.pos.ne'⟩
  obtain ⟨_,x,hx,hrx⟩ := ho
  obtain ⟨b⟩ := mirror σ.unitary
  obtain ⟨d,hbig,hdiv⟩ := slope_dvd ht b hj hs hrx
  refine h (.of_support σ x (b.pair x) (b.ne x hx) hbig fun g hg => ?_)
  obtain ⟨a,ha,he⟩ := exists_slopes g
  rw [he]
  exact hdiv g a ha hg

end OAI.RepresentationTheory.Langlands.SCusp
