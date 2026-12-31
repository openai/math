module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Paint
import OAI.NumberTheory.Langlands.LFieldNormal

/-!
# GField readability and fold size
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
open Filter Set Topology

/-- Color data readable at stage. -/
def Readable (F : GField) (f : S → Z) : Prop :=
  ∀ ⦃g h : S⦄, F.proj g = F.proj h → f g = f h

lemma eventually_contains (H : OpenSubgroup (AbsGal ℚ)) :
    ∀ᶠ F : GField in atTop, F.U ≤ H := by
  filter_upwards [eventually_ge_atTop (LField.fixed H).normal] with F hF
  have hd := LField.U_le.mpr ((LField.le_normal (LField.fixed H)).trans
    (GField.toLField_le.mpr hF))
  rwa [LField.U_fixed] at hd

lemma eventually_sub {s : Set (AbsGal ℚ)} (h : s ∈ 𝓝 1) :
    ∀ᶠ F : GField in atTop, (F.U : Set (AbsGal ℚ)) ⊆ s := by
  obtain ⟨E,_,he⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  filter_upwards [eventually_contains ⟨E.fixingSubgroup,E.fixingSubgroup_isOpen⟩] with F hF
  exact fun _ hg => he (hF hg)


lemma eventually_readable {f : S → Z} (hl : IsLocallyConstant f) :
    ∀ᶠ F : GField in atTop, Readable F f := by
  let D := {x : S × S | f x.1 ≠ f x.2}
  have hd : IsClosed D := ⟨
    ((hl.comp_continuous continuous_fst).prodMk (hl.comp_continuous continuous_snd))
      {x | ¬ x.1 ≠ x.2}⟩
  let u (x : S × S) : AbsGal ℚ := x.1 * (x.2:AbsGal ℚ)⁻¹
  have hu : Continuous u :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd).inv
  have hz : (u '' D)ᶜ ∈ 𝓝 1 := by
    refine (hd.isCompact.image hu).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨x,hx,e⟩
    exact hx (congrArg f (Subtype.ext (mul_inv_eq_one.mp e)))
  filter_upwards [eventually_sub hz] with F hF
  intro g h he
  have hx : u (g,h) ∈ F.U := F.proj_eq_one.mp (by simp [u,he])
  exact by_contra (fun hne => hF hx ⟨(g,h),hne,rfl⟩)

def palette (m : Modulation S) : Set ℝ :=
  image2 (fun a b => a*|b|) (range m.a) (range m.b)

structure Range (m : Modulation S) (A : ℝ) : Prop where
  one : 1 ≤ A
  top {x} : x ∈ palette m → x ≤ A
  ratio {x y} : y ∈ palette m → x ∈ palette m → 0 < x → y ≤ A * x


lemma Range.exists {m : Modulation S} (h : m.Basic) : ∃ A, Range m A := by
  have hf : (palette m).Finite := h.step.finite_range.image2 _ h.lc.range_finite
  obtain ⟨C,hC⟩ := hf.bddAbove
  obtain ⟨D,hD⟩ := (hf.image2 (· / ·) hf).bddAbove
  refine ⟨max (max 1 C) D,⟨le_max_of_le_left (le_max_left ..),fun hx =>
    le_max_of_le_left (le_max_of_le_right (hC hx)),fun hy hx hp => ?_⟩⟩
  exact (div_le_iff₀ hp).mp (le_max_of_le_right (hD (mem_image2_of_mem hy hx)))

/-- Upper bound on number of leaves. -/
def count (m : Modulation S) (F : GField) (p : Nat.Primes) : ℕ :=
  Nat.card ((Icc 0 ⌊m.D / logPrime p⌋) × F.G)

namespace Fold
variable {s : Fold S I} {m : Modulation S}

lemma pal (s : Fold S I) (m : Modulation S) (i) : s.A m i ∈ palette m :=
  mem_image2_of_mem (mem_range_self _) (mem_range_self _)

variable (h : s.Valid m F p)
include h

lemma occupied (i) : m.b (s.g i) ≠ 0 :=
  fun E => (h.amp i).ne' (by simp [A,E])

lemma swing (hm : m.Basic) (i) : s.x i ∈ Ioc 0 m.D :=
  hm.support (fun E => (h.amp i).ne' (by simp [A,E]))


lemma card [Fintype I] (hm : m.Basic) : Fintype.card I ≤ count m F p := by
  have hp : 0 < logPrime p := logP_pos p
  let z (i : I) : Icc 0 ⌊m.D / logPrime p⌋ :=
    ⟨⌊s.x i / logPrime p⌋,
      Int.floor_nonneg.mpr (div_nonneg (swing h hm i).1.le hp.le),
      Int.floor_mono (div_le_div_of_nonneg_right (swing h hm i).2 hp.le)⟩
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun i => (z i,F.proj (s.g i))) ?_
  intro i j e
  obtain ⟨k,hk⟩ := h.align i j
  change s.x j = s.x i + k * logPrime p at hk
  have eq : ⌊s.x i / logPrime p⌋ = ⌊s.x j / logPrime p⌋ := congrArg (Subtype.val ∘ Prod.fst) e
  rw [hk,add_div,mul_div_cancel_right₀ _ hp.ne',Int.floor_add_intCast] at eq
  have : k = 0 := by omega
  subst k
  exact h.inj i j (by simpa using hk.symm) (congrArg Prod.snd e)

end Fold

namespace Fare

variable (j : Fare F S I Z)

lemma shows {i} (g : S) :
    (j.c i).Shows g ↔ F.proj g = F.proj (j.s.g i) := by
  simp [Leaf.Shows,c,Fold.label]

variable {j} (h : j.s.Valid j.m F j.q)
include h


lemma paint (hm : j.m.Basic) (hb : Readable F j.m.b) (ht : Readable F j.tag) :
    Leaf.Palette j.c j.m j.tag := by
  refine ⟨⟨fun i => ⟨_,(j.shows _).mpr rfl⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i g hg
    rw [hb ((j.shows g).mp hg)]
    exact Fold.occupied h i
  · intro i g hg; exact (ht ((j.shows g).mp hg)).symm
  · intro i k g g' he h₁ h₂ e
    have hx : j.s.x i = j.s.x k := sub_left_inj.mp he
    rw [hb ((j.shows _).mp h₁),hb ((j.shows _).mp h₂)] at e
    simp only [c,Fold.A,hx,e]
  · intro i k
    simp only [c]
    linarith [(Fold.swing h hm i).1, (Fold.swing h hm k).2]
  · intro i k hx hg
    exact h.inj i k (sub_left_inj.mp hx) (inv_injective hg)
  · intro i g hg
    obtain ⟨k,hx,e⟩ := h.cover i g hg
    exact ⟨k,sub_left_inj.mpr hx,(j.shows g).mpr e⟩

lemma light [Fintype I] {A : ℝ} (hm : j.m.Basic) (hr : 0 ≤ j.r) (ha : Range j.m A) :
    Leaf.Light j.c A (count j.m F j.q) := by
  refine ⟨ha.one,?_,by exact_mod_cast Fold.card h hm⟩
  intro i k
  change j.r * _ ≤ _ * (j.r * _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ha.ratio (j.s.pal ..) (j.s.pal ..) (h.amp _)) hr


lemma size [Fintype I] {A Q : ℝ} (hm : j.m.Basic) (hr : 0 ≤ j.r) (ha : Range j.m A)
    (hq : 0 ≤ Q) :
    Leaf.capacity j.c Q ≤ (count j.m F j.q : ℝ) * A * Q * j.r := by
  have e : (∑ i, (j.c i).amp) ≤ (count j.m F j.q : ℝ) * (j.r * A) := calc
    _ ≤ ∑ _ : I, j.r * A :=
      Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (ha.top (j.s.pal ..)) hr)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Fold.card h hm)
        (mul_nonneg hr (zero_le_one.trans ha.one))
  refine (mul_le_mul_of_nonneg_right e hq).trans_eq ?_
  ring

end Fare
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
