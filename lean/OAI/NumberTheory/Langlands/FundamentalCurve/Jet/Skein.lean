module

import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Sb.BoxPlusPull
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.Combinatorics.Langlands.GapSup

/-!
# Generic thin packet estimate over a finite region of centers

We bound the gap of each layer to the desired cylinder plus denominator.
This one-sided form lets us split by region: the targets intersect correctly,
and for the layer we just need inclusion when restricting profile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open CategoryTheory.Langlands Combinatorics.Langlands

open ArithmeticIntersections Arith Filter Set Topology Function
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Supported in a union of spots, low height. -/
def Skein (d : Profile G) (U : Set (TimeGroup G)) (k : ℝ) (Z : Set (TimeGroup G)) : Prop :=
  (∀ x ∈ support d, ∃ z ∈ Z, x * z⁻¹ ∈ U) ∧ ∀ x, d x ≤ k

theorem Skein.mono {d : Profile G} {U V Z : Set (TimeGroup G)} {k l}
    (h : Skein d U k Z) (s : U ⊆ V) (le : k ≤ l) : Skein d V l Z :=
  ⟨fun x hx => (h.1 x hx).imp (fun _ p => ⟨p.1,s p.2⟩), fun x => (h.2 x).trans le⟩

theorem skein_singleton {d : Profile G} {U : Set (TimeGroup G)} {k z}
    (h : d.Thin U k z) : Skein d U k {z} :=
  ⟨fun _ hx => ⟨_,rfl,h.1 hx⟩, h.2⟩

variable [BorelSpace G] [IsTopologicalGroup G]

theorem Skein.induct {d : Profile G} {U Z : Set (TimeGroup G)} {k}
    (h : Skein d U k Z) (o : IsOpen U) (f : Z.Finite) (P : Profile G → Prop)
    (zero : P 0)
    (small : ∀ e z, z ∈ Z → e.Thin U k z → P e)
    (step : ∀ d a b, a + b = d → a ⊔ b = d → P a → P b → P d) : P d := by
  induction Z, f using Set.Finite.induction_on generalizing d with
  | empty =>
    have : d = 0 := by
      ext x; by_contra hx; simpa using h.1 x hx
    rwa [this]
  | @insert z Z _ _ ih =>
    let S := {x | x * z⁻¹ ∈ U}
    have m : MeasurableSet S :=
      (o.preimage (continuous_id'.mul continuous_const)).measurableSet
    refine step d (d.restrict m) (d.restrict m.compl) ?_ ?_ ?_ ?_
    · ext x; by_cases hx : x ∈ S <;> simp [hx]
    · ext x; by_cases hx : x ∈ S <;> simp [hx]
    · apply small _ z (mem_insert ..)
      refine ⟨?_,?_⟩
      · intro x hx; change x ∈ S; contrapose hx; simp [hx]
      · intro x
        apply le_trans _ (h.2 x)
        by_cases hx : x ∈ S <;> simp [hx]
    · apply ih _ (fun e w hw => small _ _ (mem_insert_of_mem z hw))
      refine ⟨?_,?_⟩
      · intro x hx
        by_cases ht : x ∈ S
        · simp [ht] at hx
        obtain ⟨w,(rfl|hw),hu⟩ := h.1 x (by simpa [ht] using hx)
        · exact False.elim (ht hu)
        · exact ⟨w,hw,hu⟩
      · intro x
        apply le_trans _ (h.2 x)
        by_cases hx : x ∈ S <;> simp [hx]

variable [CompactSpace G] {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    (l : t.Label G) (s : Sample P G) {C : R.Bundle}

def skeinStripe (w : ℝ) (b : Profile G) (X : C.Cut) : (C.tensor (t.T w)).Cut :=
  (tRight (t.T w).gen).sub X ⊔ Port.tape.D l w b C

private theorem stripe_inter [Ambient R] (h : Setup l s) {w : ℝ} (hw : 0 ≤ w)
    (b d : Profile G) (X : C.Cut) :
    skeinStripe l w (b ⊔ d) X = skeinStripe l w b X ⊓ skeinStripe l w d X := by
  change X.boxPlus (l.kernel w (b ⊔ d)) = _
  rw [(h.label.kernel_laws h.tape hw).sup]
  exact X.boxPlus_inf_right (AF.Exact.leftExact (tLeft_exact _)) _ _

variable {l s}

theorem GenericLaws.skein [Ambient R] (laws : GenericLaws l s) (h : Setup l s)
    {Y : C.Cut} (hy : s.Core C Y) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ k : ℝ, 0 < k ∧
      ∀ {w} {a b : Profile G}, a ≤ b → b.mass ≤ w →
      ∀ (X) (Z : Set (TimeGroup G)), Z.Finite →
        (∀ z ∈ Z, s.act C z Y = X) → Skein (b - a) U k Z →
        gap (layer l s .tape w a b C Y) (skeinStripe l w b X) ≤
          t.mult * (b - a).mass * ε := by
  obtain ⟨V,hv,k,hk,H⟩ := laws.thin hy ε he
  obtain ⟨U,sub,o,hu⟩ := mem_nhds_iff.mp hv
  refine ⟨U,o.mem_nhds hu,k,hk,?_⟩
  intro w a b ab bw X Z f hz sk
  let M := layer l s .tape w a b C Y
  let Good (d : Profile G) :=
    d + a ≤ b → gap M (skeinStripe l w (d + a) X) ≤ t.mult * d.mass * ε
  suffices Good (b - a) by
    simpa only [tsub_add_cancel_of_le ab] using this (tsub_add_cancel_of_le ab).le
  refine sk.induct o f Good ?_ ?_ ?_
  · intro _
    simpa only [zero_add, Profile.mass_zero, mul_zero, zero_mul, gap_nonpos]
      using (show M ≤ skeinStripe l w a X from le_trans inf_le_right le_sup_right)
  · intro d z hzm hd hdb
    have gle : M ≤ layer l s .tape w a (d + a) C Y := by
      unfold layer
      rw [← (laws.lift (P₀ := .tape) bw).restrict hy hdb]
      exact inf_le_inf le_sup_left le_rfl
    have estimate := H (P₀ := .tape) (a := a) (b := d + a) (z := z) le_add_self
      ((Profile.mass_le_mass hdb).trans bw)
      (by simpa only [add_tsub_cancel_right] using hd.mono sub le_rfl)
    rw [hz z hzm, add_tsub_cancel_right] at estimate
    apply (gap_mono_left gle _).trans
    apply le_trans _ estimate
    exact le_trans (gap_anti_right (sup_le_sup inf_le_left le_rfl) _) (gap_le_rdist ..)
  · intro d b₁ b₂ eq join g₁ g₂ db
    have le₁ : b₁ ≤ d := join ▸ le_sup_left
    have le₂ : b₂ ≤ d := join ▸ le_sup_right
    have both := add_le_add
      (g₁ ((add_le_add_left le₁ _).trans db))
      (g₂ ((add_le_add_left le₂ _).trans db))
    rw [← add_mul, ← mul_add, ← Profile.mass_add, eq] at both
    apply le_trans _ both
    nth_rw 1 [← join]
    have plus : (b₁ ⊔ b₂) + a = (b₁+a) ⊔ (b₂+a) := by ext; exact sup_add ..
    rw [plus, stripe_inter _ _ h (b.mass_nonneg.trans bw)]
    exact gap_inf₂_right ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
