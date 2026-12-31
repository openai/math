module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Console

/-!
# Hardware package

Collect console consequences, including patch stability. For the latter,
contrary dates would assemble into a calendar; but at the pointed limit
the two readings project to one echo, hence their rays from base agree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open EN Probability.Langlands.Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)


open scoped InnerProductSpace
open Response

variable {κ ι m n : Type} [Fintype ι] [DecidableEq ι]
  (l : ι → ℕ)

open _root_.Filter Topology

abbrev test (b : Ori) (w : Sensor ι) (r : c.Row) : c.Film ι :=
  fun i ↦ (c.d i).test l b w (fun j ↦ r ⟨i,j⟩)

theorem represents_test {b w r} {ξ : Tits (c.Space l)}
    (h : c.Rep (c.reading b r w) ξ) :
    UltraLimit.Represents (c.test l b w r) (ξ.ray 0 1) := by
  refine (h UltraLimit.represents_zero 1).congr
    (Eventually.of_forall fun i ↦ ?_)
  rw [radialEnd_ray, one_dilate, Score2.coneAdd_eq]
  rfl

variable [Thermal] [Fuzz]

section
variable {c l} [Fact c.Valid] (D : c.Console l)
include D

theorem Console.patch (hι : 2 ≤ Fintype.card ι)
    (b : Ori) (w : Sensor ι)
    {r r' : c.Row} (γ : c.Pane → ℂ) (ht : Tendsto γ c.all (𝓝 1))
    (he : c.Expansion r' (fun _ : Fin 1 ↦ r) (fun a _ ↦ γ a)) :
    Tendsto (fun i ↦ dist (c.test l b w r i) (c.test l b w r' i)) c.u (𝓝 0) := by
  obtain ⟨v,hv,h⟩ := he.offset b (v := fun _ ↦ 1)
    (by intro; cases b <;> simpa [orient] using ht)
  have heq : v = v 0 • Pi.single (0 : Fin 1) 1 := by
    funext i
    fin_cases i; simp

  rw [heq] at hv
  have h' := D.toFixture.read_smul hι (h 0) hv w
  have h := c.echo_read l _ b (utters_self (fun (_ : Fin 1) ↦ r) b 0) w
  simpa using (c.represents_test _ h).tendsto_dist (c.represents_test _ h')

end

/-- Availability of consoles. -/
def Hosted (s : Setup E K) (υ : Type) [Fintype υ] : Prop :=
  ∀ {I : Type} (c : Calendar s υ I) [Fact c.Valid]
    {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι → ℕ), Nonempty (c.Console l)

theorem Hosted.package [Response.Theory] (host : Hosted s υ) : Package s υ where
  realization {I c} hc ι _ _ hι V _ _ n d hd l :=
    haveI := Fact.mk hc
    (host c l).map fun D ↦ hd.realize D hι
  transfer {I c} hc n r sibling γ tap he ht b level h := by
    have := Fact.mk hc
    obtain ⟨D⟩ := host c (fun (_ : Fin (n+2)) ↦ level)
    exact D.transfer sibling b (by simp) (by simp) tap he ht 0 h
  patch {ι} _ _ hι l b w ε he := by
    by_contra! hn
    let δ (i : ℕ) := (1 : ℝ) / (i+1)
    choose d hk hv r r' hp hgt using fun i ↦ hn (δ i) (by unfold δ; positivity) i
    choose x hx hδ hr using hp
    let c : Calendar s υ ℕ := ⟨Ultrafilter.of atTop,d⟩
    have hl : c.u.toFilter ≤ atTop := Ultrafilter.of_le _
    have : Fact c.Valid := by
      refine ⟨⟨?_, Eventually.of_forall hv⟩⟩
      exact (tendsto_atTop_mono hk tendsto_id).mono_left hl
    obtain ⟨D⟩ := host c l
    let g : c.Pane → ℂ := fun a ↦ s.σ (x a.1 a.2)
    have hg : Tendsto g c.all (𝓝 1) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun a ↦ ?_) (show Tendsto (fun a ↦ δ a.1) c.all _ from
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl).comp tendsto_comap))
      exact (dist_eq_norm_sub ..).le.trans (hδ ..)

    have ht := D.patch hι b w (r := fun a ↦ r a.1 a.2) (r' := fun a ↦ r' a.1 a.2)
      g hg (Eventually.of_forall fun a ↦
        ⟨fun _ ↦ x a.1 a.2, fun _ ↦ ⟨hx ..,rfl⟩, by simpa using hr a.1 a.2⟩)
    exact he.not_ge (ge_of_tendsto ht (Eventually.of_forall fun i ↦ (hgt i).le))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
