module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Clear
import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan
import Mathlib.Topology.Algebra.Module.FiniteDimension
import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge
import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
Palette margin.

A finite list of linear gauges on widths that are strictly
positive on a compact palette have a positive margin. Thus on
a badge palette aggregate, at least this margin times total size.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hint

variable {Leg : Type} {c : ClockData Leg}

def total (x : Badge → Chip) (A : Badges) : ℝ := ∑ d ∈ A, (x d).width

def breadth (x : Badge → Chip) (A : Badges) (t : Supply.Col → c.Color) : c.Jump → ℝ :=
  ∑ d ∈ A, (x d).width • c.len (t d.col)

def Margin (K : Set c.Color)
    {I : Type} (L : I → (c.Jump → ℝ) →ₗ[ℝ] ℝ) (m : ℝ) : Prop :=
  ∀ x A t, (∀ d ∈ A, t d.col ∈ K) → ∀ i,
    m * total x A ≤ L i (breadth x A t)

variable [Fintype Leg]

lemma margin {I : Type} [Finite I] (L : I → (c.Jump → ℝ) →ₗ[ℝ] ℝ)
    {K : Set c.Color} (comp : IsCompact K) (pos : ∀ t ∈ K, ∀ i, 0 < L i (c.len t)) :
    ∃ m : ℝ, 0 < m ∧ Margin K L m := by
  let S := ⋃ i, (L i ∘ c.len) '' K
  have compact : IsCompact S :=
    isCompact_iUnion fun i => comp.image
      ((L i).continuous_of_finiteDimensional.comp c.continuous_len)

  obtain ⟨m, inS, min⟩ := (compact.insert 1).exists_isMinOn (Set.insert_nonempty ..)
    continuousOn_id
  refine ⟨m, ?_, ?_⟩
  · rcases inS with rfl | h
    · exact one_pos
    obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp h
    exact pos t ht i
  · intro x A t ht i
    simp only [total, Finset.mul_sum, breadth, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_le_sum
    intro d hd
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left
      (min (Or.inr (Set.mem_iUnion.mpr ⟨i, _, ht d hd, rfl⟩)))
      (x d).width_pos.le


lemma total_mono {x : Badge → Chip} {A B : Badges} (h : A ⊆ B) : total x A ≤ total x B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun d _ _ => (x d).width_pos.le

lemma clearance {δ u v : ℝ} (d : 0 < δ) (hu : 0 < u) (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {R j T : ℝ}, 0 < R → 0 < j → j ≤ c*R*T →
        ∀ {w H g : ℝ}, R ≤ w → u*T ≤ H → v*T ≤ g →
        0 < H ∧ j ≤ δ * (w*H) ∧ 2*j ≤ g*w := by
  let c := min (δ*u) (v/2)
  have p : 0 < c := lt_min (mul_pos d hu) (half_pos hv)
  refine ⟨c, p, ?_⟩
  intro R j T hR hj budget w H g hw hH hg
  have posT : 0 < T := pos_of_mul_pos_right (hj.trans_le budget) (by positivity)
  have pw := hR.trans_le hw
  have pg := (mul_pos hv posT).trans_le hg
  refine ⟨(mul_pos hu posT).trans_le hH, budget.trans ?_, ?_⟩
  · calc
      _ ≤ δ*u*R*T := by gcongr; exact min_le_left ..
      _ = δ*(R*(u*T)) := by ring
      _ ≤ _ := by gcongr
  · rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply budget.trans
    calc
      _ ≤ v/2*R*T := by gcongr; exact min_le_right ..
      _ = v*T*R/2 := by ring
      _ ≤ _ := by gcongr

end OAI.NumberTheory.Langlands.LatticeModifications.Hint
end

/-!
Fitting the palette margin from strict colors.

Produce a daylight threshold keeping both the forecast in its
uniform monotone range (width margin) and the peak room positive
at each interior aperture (band-gap margin).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hint

open Anchor

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {a : S.QuakeShape} {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}
  {I : Type} {e : Episode I l a}

/-- Dummy pose-free spire, for the panel gap function
(depends only on prime and shape). -/
abbrev dummy (l : S.Scope p) (a : S.QuakeShape) : Spire l :=
  ⟨l.dawn a, 0, 1, fun _ => 0⟩

structure Light (δ : ℝ) (D : Daylight S) : Prop where
  clears {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}
    {I : Type} {e : Episode I l a} :
    b.Law K R → e.Valid b K → e.Thru b K R D →
      ∀ i,
        0 < S.clock.span e.polar i ∧
        b.j ≤ δ * (b.w i * S.clock.span e.polar i) ∧
        2*b.j ≤ (dummy l a).gap e.polar i * b.w i

private def Works (δ : ℝ) (l : S.Scope p) (a : S.QuakeShape)
    (K : Set S.clock.Color) (c : ℝ) : Prop :=
  0 < c ∧ ∀ {b : Banner l a} {R : ℝ} {I : Type} {e : Episode I l a},
    b.Law K R → e.Valid b K → b.j ≤ c*R*total e.r.x e.A →
      ∀ i,
        0 < S.clock.span e.polar i ∧
        b.j ≤ δ * (b.w i * S.clock.span e.polar i) ∧
        2*b.j ≤ (dummy l a).gap e.polar i * b.w i

private theorem works {δ : ℝ} (d : 0 < δ) (l : S.Scope p) (a : S.QuakeShape)
    (K : Set S.clock.Color) : ∃ c, Works δ l a K c := by
  by_cases comp : Daylight.Compact p a K
  swap
  · exact ⟨1, one_pos, fun law => (comp law.compact).elim⟩
  let L i := (LinearMap.proj i).comp (S.clock.span (R := ℝ))
  let G i := ((dummy l a).panelRoom i).comp (S.clock.span (R := ℝ))
  have band x (hx : x ∈ K) : (dummy l a).band (S.clock.len x) :=
    (a.arr false).inBand_wallWidth p.property.pos (comp.2 x hx).1 (comp.2 x hx).2
  obtain ⟨u, hu, width⟩ := margin L comp.1 fun x hx => (comp.2 x hx).1.basic.span_pos
  obtain ⟨v, hv, gap⟩ := margin G comp.1 fun x hx => ((dummy l a).band_iff _).mp (band x hx)
  obtain ⟨c, hc, clear⟩ := clearance d hu hv
  refine ⟨c, hc, ?_⟩
  intro b R I e law valid bd i
  have eq : e.polar = breadth e.r.x e.A e.r.s0.color := by
    ext j
    simp [Episode.polar, breadth]
  rw [eq]
  exact clear law.pos law.price bd (law.lower i) (width _ _ _ valid.color i)
    (gap _ _ _ valid.color i)

theorem light (S : FieldSetup F) {δ : ℝ} (d : 0 < δ) :
    ∃ D : Daylight S, Light δ D := by
  let D : Daylight S :=
    { rate := fun {_} l {a} _ K => (works d l a K).choose
      pos := fun {_} l {a} _ K => (works d l a K).choose_spec.1 }
  refine ⟨D, ⟨?_⟩⟩
  intro p l a b K R I e law valid thru
  apply (works d l a K).choose_spec.2 law valid
  have sub : e.X ⊆ e.A := by
    rw [← valid.partition.cat.eq]
    exact Finset.subset_union_left
  exact thru.left.trans (mul_le_mul_of_nonneg_left (total_mono sub)
    (mul_pos (works d l a K).choose_spec.1 law.pos).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Hint
