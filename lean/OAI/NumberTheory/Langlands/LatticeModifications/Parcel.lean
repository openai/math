module

public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# Constant-height parcels

Criteria for coverage and approximation of envelopes, on clopens.
Give a parcel by a finite set at each raw index; it is affordable
when total cost in capsule units is bounded.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Topology
open scoped Ac

namespace OrderSheet

variable {I : Type*} {S : I → Type*} {A : Type*} {U : UFrame I}
variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
variable {B : OrderSheet U S A} {s : Set (Σ i, S i)} {c : ℝ} {a : A}

private lemma tab_mono {t} (w : B.writes s) (w' : B.writes t) (e : s ⊆ t) :
    B.take (s.indicator fun _ => c) ≤ B.take (t.indicator fun _ => c) := by
  refine (B.files_tab w c).take_mono (B.files_tab w' c) (.of_forall fun x hx => ?_)
  by_cases h : x ∈ s
  · simp [h, e h]
  · simp [h] at hx

lemma approx_sees [RankCC A] (ha : B.surface.Forms a (U.sees s) (fun _ => c))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t ⊆ s, B.writes t ∧ gap a (B.take (t.indicator fun _ => c)) < ε := by
  let D := {x | ∃ t ⊆ s, B.writes t ∧ x = B.take (t.indicator fun _ => c)}
  have le : ∀ x ∈ D, x ≤ a := by
    rintro _ ⟨_, sub, w, rfl⟩
    exact covers_sees.mp ha.covers w sub
  have dir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨_, sub, w, rfl⟩ _ ⟨_, sub', w', rfl⟩
    exact ⟨_, ⟨_, Set.union_subset sub sub', w.union w', rfl⟩,
      tab_mono w (w.union w') Set.subset_union_left, tab_mono w' (w.union w') Set.subset_union_right⟩
  obtain ⟨b, hb, ap⟩ := directed_rank_limit D
    ⟨_, ∅, Set.empty_subset _, B.writes_empty, rfl⟩ dir (fun _ hx => rk_mono (le _ hx))
    (RankCC.complete ⊥ a) (fun _ hx => ⟨bot_le, le _ hx⟩)
  have ab := ha.le (covers_sees.mpr fun _ w sub => hb ⟨_, sub, w, rfl⟩)
  obtain ⟨_, ⟨_, sub, w, rfl⟩, g⟩ := ap ε hε
  exact ⟨_, sub, w, (gap_mono_left ab _).trans_lt g⟩

end OrderSheet

universe u
variable {I : Type u} {U : UFrame I} {sites : I → Type*}

abbrev LotList (sites : I → Type*) := ∀ i, Finset (sites i)

def LotList.support (f : LotList sites) : Set (Σ i, sites i) :=
  {x | x.2 ∈ f x.1}

def LotList.In (f : LotList sites) (U : UFrame I) (s : Set (Σ i, sites i)) : Prop :=
  ∀ᶠ i in U.f, ∀ x ∈ f i, ⟨i,x⟩ ∈ s

namespace Capsule

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  (c : Capsule C sites)

def Affordable (U : UFrame I) (f : LotList sites) : Prop :=
  ∃ k > 0, ∀ᶠ i in U.f, (f i).card * c.mass i ≤ k * c.unit i

def parcelRaw (v : Viewport U) (f : LotList sites) (h : ℝ) (i : I) :
    Sb (c.bus v i) :=
  (f i).sup (fun x => c.item v i x h)

variable {c} (hc : c.Valid U) (v : Viewport U)
  {f : LotList sites} {s : Set (Σ i, sites i)}

lemma Affordable.writes (hf : c.Affordable U f) :
    (c.book hc v).Writes f.support := by
  obtain ⟨k,-,h⟩ := hf
  exact (c.writes_iff hc v _).mpr
    ⟨k, h.mono fun i hi => ⟨_, fun _ => id, hi⟩⟩

lemma lotList (w : (c.book hc v).Writes s) :
    ∃ f : LotList sites, c.Affordable U f ∧ ∀ᶠ i in U.f, ∀ x, x ∈ f i ↔ (⟨i,x⟩ ∈ s) := by
  classical
  let f i := if h : {x : sites i | ⟨i,x⟩ ∈ s}.Finite then h.toFinset else ∅
  have e : ∀ᶠ i in U.f, ∀ x, x ∈ f i ↔ (⟨i,x⟩ ∈ s) :=
    w.finite.mono fun i hi => by simp [f,hi]
  obtain ⟨k, h⟩ := (c.writes_iff hc v _).mp w
  refine ⟨f, ⟨max k 1, one_pos.trans_le (le_max_right ..), ?_⟩, e⟩
  filter_upwards [e,h] with i hi hl
  obtain ⟨l,g,b⟩ := hl
  have ecard : ((f i).card : ℝ) ≤ l.card :=
    Nat.cast_le.mpr (Finset.card_le_card (fun x hx => g x ((hi x).mp hx)))
  exact (mul_le_mul_of_nonneg_right ecard (c.mass_pos i).le).trans
    (b.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (c.unit_pos i).le))

variable [Serre.Available.{u}] {h : ℝ}

def parcel (c : Capsule C sites) (v : Viewport U) (f : LotList sites) (h : ℝ) :=
  (c.sound v).capture (c.parcelRaw v f h)

lemma parcel_shows_take (w : (c.book hc v).Writes s)
    (e : ∀ᶠ i in U.f, ∀ x, x ∈ f i ↔ (⟨i,x⟩ ∈ s)) :
    (c.sound v).Shows (c.parcelRaw v f h) ((c.book hc v).book.take (s.indicator fun _ => h)) := by
  refine ((c.book hc v).shows_take ((c.book hc v).book.files_tab w h)).congr ?_
  filter_upwards [e] with i hi
  rw [SaleBook.basket_eq _ _ (f i), parcelRaw]
  · apply Finset.sup_congr rfl
    intro x hx
    rw [Set.indicator_of_mem ((hi x).mp hx)]
    rfl
  · intro x h
    rw [hi]
    by_contra n
    simp [n] at h

include hc in
lemma Affordable.shows (hf : c.Affordable U f) (h) :
    (c.sound v).Shows (c.parcelRaw v f h) (c.parcel v f h) := by
  have g := parcel_shows_take (h := h) (f := f) hc v (hf.writes hc v) (.of_forall fun _ _ => .rfl)
  rwa [parcel, g.capture]

variable {hc v} {a : (c.sound v).Pic (c.bus v)}

lemma covers_parcel_iff :
    (c.book hc v).book.surface.Covers a (U.sees s) (fun _ => h) ↔
    ∀ f : LotList sites, c.Affordable U f → f.In U s → c.parcel v f h ≤ a := by
  constructor
  · intro g f hf hfs
    have sub : U.sees f.support ⊆ U.sees s :=
      (U.sees_subset_iff).mpr hfs
    rw [parcel, (parcel_shows_take (h := h) (f := f) hc v (hf.writes hc v)
      (.of_forall fun _ _ => .rfl)).capture]
    exact OrderSheet.covers_sees.mp (g.subdomain sub) (hf.writes hc v) Set.Subset.rfl
  · intro g
    rw [OrderSheet.covers_sees]
    intro t w sub
    obtain ⟨f, hf, e⟩ := lotList hc v w
    rw [← (parcel_shows_take hc v w e).capture]
    exact g f hf (e.mono fun _ hi _ hx => sub ((hi _).mp hx))

lemma approx_parcel [U.CI]
    (ha : (c.book hc v).book.surface.Forms a (U.sees s) (fun _ => h)) (ε) (hε : 0 < ε) :
    ∃ f : LotList sites, c.Affordable U f ∧ f.In U s ∧ gap a (c.parcel v f h) < ε := by
  obtain ⟨t, sub, w, g⟩ := OrderSheet.approx_sees ha ε hε
  obtain ⟨f, hf, e⟩ := lotList hc v w
  rw [← (parcel_shows_take hc v w e).capture] at g
  exact ⟨f, hf, e.mono (fun _ hi _ hx => sub ((hi _).mp hx)), g⟩
