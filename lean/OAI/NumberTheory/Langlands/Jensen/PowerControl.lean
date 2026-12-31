module

public import OAI.NumberTheory.Langlands.Jensen.Power.Criterion
public import OAI.NumberTheory.Langlands.Jensen.TameDefs
import OAI.NumberTheory.Langlands.Jensen.Power.PowerDecay
import OAI.NumberTheory.Langlands.JensenReg
import OAI.NumberTheory.Langlands.Jensen.ExpBound
import OAI.NumberTheory.Langlands.BLine.HarmMax

/-!
# Uniform estimates from tame generators
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open Rack BLine Filter Topology Set

section

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Like `TameOn`, allowing a change of origin in the tail condition.
That origin is fixed across the open set but can depend on the generator. -/
structure RebasedOn (U : Set (BLine K)) (x : K → S A) : Prop where
  tail : ∃ o, ∀ p, p ∈ U → ∃ c > 0, ∃ M, ∀ᶠ z in p.cn, ExpBound (displacement o (x z)) c M
  small (z) : pt z ∈ U → ∀ c > 0, ∀ M > 1,
    ∀ᶠ y in 𝓝 z, ExpBound (displacement (x z) (x y)) c M

lemma TameOn.rebased {U : Set (BLine K)} {x : K → S A} (hx : TameOn U x) :
    RebasedOn U x :=
  ⟨⟨0,hx.tail⟩,hx.small⟩

end

namespace Power

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
  {D : Deck S K}

omit [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K] in
private lemma letters (hfin : D.Finite) {α : Type*} {l : Filter α}
    {P : ∀ A, (K → S A) → α → Prop}
    (h : ∀ {A} {x}, x ∈ D.letters A → ∀ᶠ t in l, P A x t) :
    ∀ᶠ t in l, ∀ {A} {x}, x ∈ D.letters A → P A x t := by
  have hh : ∀ᶠ t in l, ∀ p : (Σ A, K → S A), p.2 ∈ D.letters p.1 → P p.1 p.2 t :=
    hfin.1.eventually_all.mpr fun _ => h
  exact hh.mono fun _ ht A x => ht ⟨A,x⟩

variable {b : Box K}

private lemma tones (hfin : D.Finite)
    (ht : ∀ {h}, h ∈ D.tones → HarmOn b.set h) :
    ∃ B ≥ 0, ∀ z, pt z ∈ b.set → ∀ y, pt y ∈ b.set →
      ∀ h ∈ D.tones, |h y - h z| ≤ B := by
  have he : ∀ᶠ B in atTop, ∀ h ∈ D.tones, ∀ z, pt z ∈ b.set → |h z| ≤ B := by
    refine hfin.2.eventually_all.mpr fun h hh => ?_
    obtain ⟨M,hM⟩ := (ht hh).regOn.bounded_of_compact b.isCompact
    simp only [Real.dist_eq, sub_zero] at hM
    exact eventually_atTop.2 ⟨M, fun _ hle z hz => (hM z hz).trans hle⟩
  obtain ⟨B,hb,h⟩ := ((eventually_ge_atTop 0).and he).exists
  refine ⟨B+B, add_nonneg hb hb, fun z hz y hy f hf => ?_⟩
  exact (abs_sub ..).trans (add_le_add (h f hf y hy) (h f hf z hz))

omit [IsAlgClosed K] in
private lemma small (hs : S.Convolution)
    (hfin : D.Finite)
    (ht : ∀ {h}, h ∈ D.tones → HarmOn b.set h)
    {z : K} (hz : pt z ∈ b.set)
    (hl : ∀ {A} {x}, x ∈ D.letters A → ∀ c > 0,
      ∀ᶠ y in 𝓝 z, ExpBound (displacement (x z) (x y)) c 2)
    (k : ℕ) {d : ℝ} (hd : 0 < d) (i : Side) :
    ∀ᶠ y in 𝓝 z, D.Near i k d z y := by
  obtain ⟨c,hr⟩ := exists_small k hd
  have he : ∀ᶠ y in 𝓝 z, ∀ {A} {x}, x ∈ D.letters A →
      ExpBound (displacement (x z) (x y)) c 2 :=
    letters hfin (fun hx => hl hx c hr.c_pos)

  have he' : ∀ᶠ y in 𝓝 z, ∀ h ∈ D.tones, h y = h z :=
    hfin.2.eventually_all.mpr fun _ hh => (ht hh _ hz).constant_pt
  filter_upwards [he, he'] with y hy hy'
  exact hr.near hs hy (fun h hh => by simp [hy' h hh]) _

omit [IsAlgClosed K] in
private lemma compact_uniform {P : ℝ → K → Prop}
    (mono : ∀ {r s}, r ≤ s → ∀ z, P r z → P s z)
    (loc : ∀ p ∈ b.set, ∃ r, ∀ᶠ z in p.cn, P r z) :
    ∀ᶠ r in atTop, ∀ z, pt z ∈ b.set → P r z := by
  let W (r : ℝ) := {p : BLine K | ∀ᶠ z in p.cn, P r z}
  have h : Monotone W := by
    intro r s hrs p hp
    exact (show ∀ᶠ z in p.cn, P r z from hp).mono (mono hrs)
  obtain ⟨r,hr⟩ := b.isCompact.elim_directed_cover W
    (fun _ => isOpen_iff_mem_nhds.mpr fun _ hp => eventually_cn hp)
    (fun p hp => mem_iUnion.mpr (loc p hp)) h.directed_le
  refine eventually_atTop.2 ⟨r, fun s hs z hz => mono hs z ?_⟩
  have he : ∀ᶠ y in (pt z).cn, P r y := hr hz
  rw [cn_pt] at he
  exact he.self_of_nhds

variable {U : Set (BLine K)}

omit [IsAlgClosed K] in
private lemma bound {x : K → S A} (hx : RebasedOn U x) (hb : b.set ⊆ U) :
    ∀ᶠ r in atTop, ∃ o, ∀ z, pt z ∈ b.set →
      ExpBound (displacement o (x z)) (max r 1)⁻¹ (max r 1) := by
  obtain ⟨o,tail⟩ := hx.tail
  suffices h : ∀ᶠ r in atTop, ∀ z, pt z ∈ b.set →
      ExpBound (displacement o (x z)) (max r 1)⁻¹ (max r 1) from
    h.mono fun _ h => ⟨o,h⟩
  refine compact_uniform ?_ ?_
  · intro r s hrs z h
    have hle := max_le_max_right (1 : ℝ) hrs
    exact (h.of_le (inv_anti₀ (by positivity) hle)).mono hle
  · intro p hp
    obtain ⟨c,hc,M,h⟩ := tail p (hb hp)
    refine ⟨max M c⁻¹, h.mono fun z hz => ?_⟩
    have hle : (max (max M c⁻¹) 1)⁻¹ ≤ c := by
      calc
        _ ≤ c⁻¹⁻¹ := inv_anti₀ (by positivity) (le_max_of_le_left (le_max_right ..))
        _ = c := inv_inv c
    exact (hz.of_le hle).mono (le_max_of_le_left (le_max_left ..))

lemma estimates_rebased {g : Gens S K} (hs : S.Convolution)
    (ht : ∀ {A} {x}, x ∈ g A → RebasedOn U x) (i : Side) :
    Estimates U g i := by
  intro b hb D hfin hl hh
  constructor
  · intro k
    have h : ∀ᶠ r in atTop, ∀ {A} {x}, x ∈ D.letters A →
        ∃ o, ∀ z, pt z ∈ b.set → ExpBound (displacement o (x z)) (max r 1)⁻¹ (max r 1) :=
      letters hfin (fun hx => bound (ht (hl _ hx)) hb)
    obtain ⟨r,h⟩ := h.exists
    obtain ⟨B,hb',hB⟩ := tones hfin hh
    let c := (max r 1)⁻¹ / 2
    have hc : 0 < c := by unfold c; positivity
    obtain ⟨d,hd,hr⟩ := exists_large k hc (le_max_right r 1) hb'
    refine ⟨d,hd, fun z hz y hy => hr.near hs ?_ (hB z hz y hy) i⟩
    intro A x hx
    have h₂ : 2 * c = (max r 1)⁻¹ := by unfold c; ring
    obtain ⟨o,ho⟩ := h hx
    apply ExpBound.triangle (y := o) hc.le
    · rw [h₂]; exact (ho z hz).symm
    · rw [h₂]; exact ho y hy
  · intro k d hd z hz
    exact small hs hfin hh hz (fun hx c hc => (ht (hl _ hx)).small z (hb hz) c hc 2 (by norm_num))
      k hd i

lemma estimates {g : Gens S K} (hs : S.Convolution)
    (ht : ∀ {A} {x}, x ∈ g A → TameOn U x) (i : Side) :
    Estimates U g i :=
  estimates_rebased hs (fun hx => (ht hx).rebased) i

end Power

end OAI.NumberTheory.Langlands.Jensen
