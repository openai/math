module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Coupon

/-!
# Coupon secant lower bounds through a domain

The arrays themselves need just contribute secants in the physical book.
Any domain that sweeps them up reaps at least the same clip value
in limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Filter Topology
open scoped Ac

universe u
variable {I : Type u} {U : UFrame I} {sites : I → Type*}

private lemma thru {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    {B : OrderSheet U sites A} {D : Set (U.Sky sites)}
    {a : A} {s : Set (Σ i, sites i)}
    (hs : B.writes s) (sub : U.sees s ⊆ D) {b c : ℝ} (bc : b ≤ c)
    (h : B.surface.Covers a D (fun _ => c)) :
    gap (B.take (s.indicator fun _ => c)) (B.take (s.indicator fun _ => b)) ≤
      clip a ⊥ (c-b) := by
  have cf := B.files_tab hs c
  refine le_trans ?_ (clip_mono_left
    (OrderSheet.covers_take h cf (OrderSheet.within_tab (fun _ hs => ⟨sub hs, le_rfl⟩))) _ _)
  rw [clip_eq_gap,sup_bot_eq]
  apply gap_anti_right
  have e := sub_nonneg.mpr bc
  rw [← cf.take_sub e]
  apply (cf.sub e).take_mono (B.files_tab hs b)
  refine .of_forall fun x _ => ?_
  by_cases hx : x ∈ s
  · simp [hx]
  · simpa [hx] using e


variable [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : Capsule C sites} {ok : X.Valid U} {v : Viewport U}

structure Glint (X : Capsule C sites) (v : Viewport U) (i : I) (P : sites i → Prop)
    (b c cash earn : ℝ) : Prop where
  trays : ∃ l : Finset (sites i), (∀ x ∈ l, P x) ∧
    (l.card * X.mass i ≤ cash * X.unit i) ∧
    (earn * (v.width i * X.unit i) ≤ gap
      (l.sup fun x => X.item v i x c) (l.sup fun x => X.item v i x b))

lemma glimmer {P : ∀ i, sites i → Prop} {D : Set (U.Sky sites)}
    (sub : U.sees {x | P x.1 x.2} ⊆ D)
    {cash earn : I → ℝ} {r k b c : ℝ} (bc : b ≤ c)
    (hc : Tendsto cash U.f (𝓝 k)) (hr : Tendsto earn U.f (𝓝 r))
    (event : ∀ᶠ i in U.f, Glint X v i (P i) b c (cash i) (earn i))
    {a} (h : (X.book ok v).book.surface.Covers a D (fun _ => c)) :
    r ≤ clip a ⊥ (c-b) := by
  choose! l hl using fun i (h : Glint X v i (P i) b c (cash i) (earn i)) => h.trays
  let t : Set (Σ i, sites i) := {x | x.2 ∈ l x.1}
  have st : U.sees t ⊆ D := by
    apply Set.Subset.trans _ sub
    refine UFrame.sees_subset.mpr (UFrame.eventually_sites.mpr ?_)
    filter_upwards [event] with i hi using fun x hx => (hl i hi).1 x hx
  have w : (X.book ok v).Writes t := by
    apply (X.writes_iff ..).mpr
    refine ⟨k+1, ?_⟩
    filter_upwards [event,hc.eventually (ge_mem_nhds (lt_add_one k))]
      with i hi hi' using
      ⟨l i,fun _ => id, (hl i hi).2.1.trans
        (mul_le_mul_of_nonneg_right hi' (X.unit_pos _).le)⟩
  have showt := Capsule.shows_trays (l:=l) w (.of_forall (fun _ _ => Iff.rfl))
  refine le_trans ?_ (thru w st bc h)
  apply le_of_tendsto_of_tendsto hr ((showt c).gap (showt b))
  filter_upwards [event] with i hi
  exact (le_div_iff₀ ((X.sound v).scale_pos _)).mpr (hl i hi).2.2

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce

