module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Trimming a wider palette

If an ordinary word has width approaching the smaller face,
we can trim to that face while keeping **all marks**. We still
require marks to be on the smaller face, as for a subword of an
allowed word there.

`crop`, `waste`: trim and remainder.
`stray_split`: all word/marker/width credentials.
`extendPrice`: propose wider prices, by pushing narrow prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo

open PIT Supply Filter Bursary
open scoped Ac

variable (F : Face)

def keep (t : Token) : Bool :=
  match t.kind with
  | .step k => decide ((t.slot, k) ∈ F)
  | _ => true

def crop (A : Tokens) : Tokens := A.filter (keep F · = true)
def waste (A : Tokens) : Tokens := A \ crop F A

/-- Move from palette F to H for width y. -/
structure Wing (H : Face) (y : Qty) : Prop where
  subset : F ⊆ H
  slots : F.slots = H.slots
  white : F.White y

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

/-- Coins chosen for every year and difference. -/
abbrev Fleet (M : Machine I) := ∀ i D, EntryCoin M i D

def extendPrice (Q : Plate p) (u : Fleet M) : Plate p := fun i A =>
  ((p i).eye.map (put M i (crop F A) (waste F A) A (u i _))).push (Q.cut i (crop F A))

/-- Certified mints for all steps as differences. -/
def Funded (U : UFrame I) (K : I → Kit) (u : Fleet M) : Prop :=
  ∀ᶠ i in U.f, ∀ D, D ⊆ (K i).tokens → D.Steps → Mint M i D (u i D)

abbrev crops (A : I → Tokens) (i) := crop F (A i)
abbrev excess (A : I → Tokens) (i) := waste F (A i)

structure Stray (s : Station I) (y : Qty) (m : I → Marker) (A : I → Tokens) : Prop
    extends Gentle s y m A where
  fits : ∀ᶠ i in s.U.f, (A i).Fits F
  plain : ∀ᶠ i in s.U.f, (A i).Plain

structure Divide (s : Station I) (y : Qty) (m : I → Marker) (A : I → Tokens) : Prop where
  wide : Gentle s y m (crops F A)
  narrow (d) : Gentle {s with F := F, starts := d} y m (crops F A)
  plain : ∀ᶠ i in s.U.f, (crop F (A i)).Plain
  tender : Tender s (excess F A)
  fits : Fits s (crops F A) m (excess F A)

section
variable {F} {A : Tokens}

theorem crop_subset : crop F A ⊆ A := Finset.filter_subset ..

theorem waste_subset : waste F A ⊆ A := Finset.sdiff_subset

theorem crop_disjoint : Disjoint (crop F A) (waste F A) :=
  Finset.sdiff_disjoint.symm

theorem crop_union : crop F A ∪ waste F A = A := by
  rw [Finset.union_comm]
  exact Finset.sdiff_union_of_subset crop_subset

theorem crop_plain (a : A.Plain) : (crop F A).Plain :=
  fun _ h => a _ (crop_subset h)

theorem crop_marked {K : Kit} {m : Marker} (h : K.Marked A m) : K.Marked (crop F A) m := by
  refine h.mono crop_subset fun t ht => Finset.mem_filter.mpr ⟨h.subset ht, ?_⟩
  obtain ⟨_, _, rfl⟩ := Marker.mem_word.mp ht
  rfl

theorem waste_step {t : Token} (h : t ∈ waste F A) :
    ∃ k, t.kind = .step k ∧ (t.slot, k) ∉ F := by
  obtain ⟨ht, w⟩ := Finset.mem_sdiff.mp h
  have e : keep F t ≠ true := fun z => w (Finset.mem_filter.mpr ⟨ht, z⟩)
  cases g : t.kind <;> simp [keep, g] at e
  exact ⟨_, rfl, e⟩

theorem waste_steps : (waste F A).Steps := by
  intro t ht
  obtain ⟨_, g, _⟩ := waste_step ht
  exact ⟨_, g⟩

theorem waste_nonneg : 0 ≤ (waste F A).width :=
  fun _ => Finset.sum_nonneg fun t ht => by
    obtain ⟨_, g, _⟩ := waste_step ht
    simp only [Token.width, g]
    split
    · split
      · exact (mesh_pos _).le
      · exact le_rfl
    · exact le_rfl

theorem waste_width : (waste F A).width = A.width - (crop F A).width :=
  Tokens.width_sdiff crop_subset

private theorem zero {t : Token} {k} (g : t.kind = .step k) {c : Col} (e : c ≠ (t.slot, k)) :
    t.width c = 0 := by
  simp only [Token.width, g]
  split
  · rw [ite_eq_right]
    exact fun z => e (Prod.ext ‹_› z)
  · rfl

theorem crop_width {c : Col} (hc : c ∈ F) : (crop F A).width c = A.width c := by
  have z : (waste F A).width c = 0 := Finset.sum_eq_zero fun t ht => by
    obtain ⟨_, g, n⟩ := waste_step ht
    exact zero g (fun e => n (e ▸ hc))
  rw [waste_width, Pi.sub_apply] at z
  exact (sub_eq_zero.mp z).symm

theorem crop_support (a : A.Plain) : F.supports (crop F A).width := by
  refine fun c hc => Finset.sum_eq_zero fun t ht => ?_
  obtain ⟨tA, g⟩ := Finset.mem_filter.mp ht
  cases e : t.kind with
  | step _ =>
    simp [keep, e] at g
    exact zero e (fun z => hc (z ▸ g))
  | dust _ => exact (a _ tA _ e).elim
  | mark _ _ => simp [Token.width, e]

theorem crop_le {x : Qty} (a : A.Plain) (supp : F.supports x) (n : x ≤ A.width) :
    x ≤ (crop F A).width := by
  intro c
  by_cases hc : c ∈ F
  · rw [crop_width hc]
    exact n c
  rw [supp c hc, crop_support a c hc]

theorem crop_nonneg (a : A.Plain) (n : 0 ≤ A.width) :
    0 ≤ (crop F A).width := crop_le a F.supports_zero n

end

variable {F} {A : I → Tokens} {m : I → Marker} {y : Qty}

theorem stray_split (w : Wing F s.F y) (h : Stray F s y m A) : Divide F s y m A := by
  have sub : ∀ᶠ i in s.U.f, crops F A i ⊆ A i := .of_forall fun _ => crop_subset
  have diff : ∀ᶠ i in s.U.f, excess F A i ⊆ A i := .of_forall fun _ => waste_subset
  have sup : ∀ᶠ i in s.U.f, F.supports (crops F A i).width := h.plain.mono fun _ => crop_support
  have wide : Gentle s y m (crops F A) := by
    refine ⟨h.white, sup.mono fun _ z => z.mono w.subset,
      (h.plain.and h.nonneg).mono fun _ z => crop_nonneg z.1 z.2, ?_,
      h.allowed.mono sub, h.spare.mono sub,
      h.marked.mono fun _ z => ⟨crop_marked z.1, z.2⟩, h.gate⟩
    apply tendsto_pi_nhds.mpr
    intro c
    by_cases hc : c ∈ F
    · exact (tendsto_pi_nhds.mp h.tendsto c).congr fun _ => (crop_width hc).symm
    exact tendsto_const_nhds.congr' (sup.mono fun _ z =>
      (w.white.supports c hc).trans (z c hc).symm)
  refine ⟨wide, fun d => ⟨w.white, sup, wide.nonneg, wide.tendsto,
    ⟨wide.allowed.valid, h.fits.mono fun _ z => z.mono crop_subset⟩, wide.spare,
    wide.marked.mono fun _ z => ⟨z.1, z.2.trans w.slots.symm⟩, ?_⟩,
    h.plain.mono fun _ => crop_plain, ?_, ?_⟩
  · exact h.gate.mono fun _ z n => z (n.mono w.subset)
  · refine ⟨h.allowed.mono diff, h.spare.mono diff, s.F.supports_zero, ?_,
      .of_forall fun _ => waste_nonneg, ?_⟩
    · filter_upwards [h.current, wide.current] with i r c
      rw [excess, waste_width]
      exact r.sub c
    · have k := h.tendsto.sub wide.tendsto
      rw [sub_self] at k
      exact k.congr fun _ => waste_width.symm
  · refine ⟨.of_forall fun _ => crop_disjoint, ?_⟩
    filter_upwards [h.marked, wide.marked] with i a b
    exact a.1.before.mono (fun _ z => Finset.mem_sdiff.mpr
      ⟨waste_subset z, fun t => Finset.disjoint_left.mp crop_disjoint (b.1.subset t) z⟩)
      (Finset.Subset.refl _)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo
