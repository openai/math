module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Domain
import OAI.NumberTheory.Langlands.LatticeModifications.Net

/-!
# Anchor domains fit tiers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open FieldSetup Plaque MGL Filter Set
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

attribute [local instance] actionReanchor

private lemma bounds {q : l.Quake} (x : q.Pair) (s t : Bool) (m : ℤ) :
    (x.string s).Bounded m → (x.string t).Bounded m := by
  intro hs
  have hs' := (Tags.String.bounded_iff_zero (x := x.string s)).mp hs
  refine (Tags.String.bounded_iff_zero (x := x.string t)).mpr ?_
  have h := x.compat.2 0 0 (by simp)
  cases s <;> cases t <;> first | exact hs' | rw [h]; exact hs' | rw [← h]; exact hs'

private lemma containsFoot {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
    [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
    [TopologicalSpace J] [TopologicalSpace D]
    [Group H] [TopologicalSpace H]
    {g : Geo J D H} (ok : g.OK) (E : CompactExhaustion D) (f : g.Foot) :
    ∀ᶠ n in atTop, f.trace ⊆ E n := by
  have h := f.mask.property.compact.image (f := g.shift f.base)
    (ok.continuous_shift.comp (continuous_const.prodMk continuous_id))
  obtain ⟨n,hn⟩ := E.exists_superset_of_isCompact h
  exact (eventually_ge_atTop n).mono fun _ le =>
    (image_mono subset_closure).trans (hn.trans (E.subset le))

variable {b : Bank} {v0 : Venue l y} {A : Badges} (ok : l.geometry.OK)
  (a : MSAnchor b v0 A) (r : Station I l y)

private lemma containsString (z : A.slots) (s : a.side z) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ a.domain r,
      let t := (x.2.pair z).string s
      t.Bounded n ∧ t.Anchored ((n : ℝ)+1)⁻¹ n := by
  obtain ⟨j,hj⟩ := Finite.exists_min (a.depth z s)
  let d := a.depth z s j
  have hd : 0 < d := (a.native z s).pos _
  obtain ⟨m,hm⟩ := (a.center z s).exists_bounded
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hd
  have := Scope.tilt_separable p
  filter_upwards [Tags.String.often_anchor (a.center z s) d,
    eventually_ge_atTop k, eventually_ge_atTop m.toNat]
    with n hn le ge x hx
  have h : Tags.String.Synch d (a.center z s) ((x.2.pair z).string s) :=
    (hx.2.2 z s).mono hj
  refine ⟨((h.bounded_iff hd).mp hm).weaken (by omega), (h.anchor_iff.mp hn).mono ?_ le_rfl⟩
  rw [one_div] at hk
  apply le_trans _ hk.le
  gcongr

include ok

private lemma fits :
    ∀ᶠ n in atTop, a.domain r ⊆ b.tier r A n := by
  filter_upwards [eventually_all.mpr fun z => containsFoot ok S.levels (a.foot z),
    eventually_all.mpr fun z => eventually_all.mpr (containsString a r z)]
    with n hFoot h x hx
  refine ⟨⟨?_,hx.1⟩, ?_⟩
  · intro z
    obtain ⟨s,hs⟩ := (a.uses z).nonempty
    exact ⟨hFoot z (hx.2.1 z), fun t => bounds _ s t _ (h z ⟨s,hs⟩ x hx).1⟩
  · exact fun z => (b.sideCount_iff_uses _ _).mpr ⟨_, a.uses z, fun s => (h z s x hx).2⟩

lemma fits_regions (s : Finset (MSAnchor b v0 A)) :
    ∃ n, regions r s ⊆ b.tier r A n := by
  obtain ⟨n,h⟩ := (eventually_all.mpr fun a : s => fits ok a.1 r).exists
  exact ⟨n, iUnion₂_subset fun a ha => h ⟨a,ha⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
