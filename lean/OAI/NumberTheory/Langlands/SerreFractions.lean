module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Functors out of a localization

If we have a localization with calculus of right fractions, additive functors inverting the
denominators descend to it. Naturality is tested on arrows before localization.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac}

@[expose] def AF.Inverts (G : AF C D) (W : {X Y : C} → Mor X Y → Prop) : Prop :=
  ∀ ⦃X Y⦄ ⦃s : Mor X Y⦄, W s → (G.map s).IsIso

namespace Serre.Data

structure RightFrac (d : Data C) (W : {X Y : C} → Mor X Y → Prop) : Prop where
  inverts : d.F.Inverts W
  roof : ∀ {X Y} (g : Mor (d.F X) (d.F Y)),
    ∃ (A : C) (s : Mor A X) (f : Mor A Y), W s ∧ d.F.map s ≫ₐ g = d.F.map f
  cancel : ∀ {X Y} {f g : Mor X Y}, d.F.map f = d.F.map g →
    ∃ (A : C) (s : Mor A X), W s ∧ s ≫ₐ f = s ≫ₐ g

namespace RightFrac

variable {d : Data C} {W : {X Y : C} → Mor X Y → Prop} (r : d.RightFrac W)

section Desc

variable {G : AF C D} (hG : G.Inverts W)
variable {X Y Z : C}

include r hG

theorem congr {a b : Mor X Y} (h : d.F.map a = d.F.map b) : G.map a = G.map b := by
  obtain ⟨_, _, ws, e⟩ := r.cancel h
  exact (hG ws).cancel_left.mp (by rw [← G.map_seq, ← G.map_seq, e])

theorem exists_desc (g : Mor (d.F X) (d.F Y)) :
    ∃ b : Mor (G X) (G Y), ∀ {A} (s : Mor A X) (f : Mor A Y),
      d.F.map s ≫ₐ g = d.F.map f → G.map s ≫ₐ b = G.map f := by
  obtain ⟨B, t, a, wt, eq⟩ := r.roof g
  obtain ⟨b, hb⟩ : ∃ b, G.map t ≫ₐ b = G.map a :=
    ⟨_, (hG wt).iso.hom_seq_eq_iff.mpr rfl⟩
  refine ⟨b, ?_⟩
  intro A s f h
  let i := (r.inverts wt).iso
  obtain ⟨U, u, p, wu, k⟩ := r.roof (d.F.map s ≫ₐ i.inv)
  have k₁ : d.F.map (u ≫ₐ s) = d.F.map (p ≫ₐ t) := by
    rw [d.F.map_seq, d.F.map_seq, ← k]
    change _ = _ ≫ₐ i.hom
    simp
  have k₂ : d.F.map (u ≫ₐ f) = d.F.map (p ≫ₐ a) := by
    rw [d.F.map_seq, d.F.map_seq, ← h, ← eq]
    rw [← Mor.seq_assoc, ← d.F.map_seq, k₁, d.F.map_seq, Mor.seq_assoc]
  apply (hG wu).cancel_left.mp
  rw [← Mor.seq_assoc, ← G.map_seq, ← G.map_seq, r.congr hG k₁, r.congr hG k₂]
  rw [G.map_seq, G.map_seq, Mor.seq_assoc, hb]

def descMap (g : Mor (d.F X) (d.F Y)) : Mor (G X) (G Y) :=
  (r.exists_desc hG g).choose

theorem descMap_spec {g : Mor (d.F X) (d.F Y)} {A} {s : Mor A X} {f : Mor A Y}
    (h : d.F.map s ≫ₐ g = d.F.map f) :
    G.map s ≫ₐ r.descMap hG g = G.map f :=
  (r.exists_desc hG g).choose_spec s f h

theorem descMap_map (f : Mor X Y) : r.descMap hG (d.F.map f) = G.map f := by
  simpa using r.descMap_spec hG
    (show d.F.map (aid X) ≫ₐ d.F.map f = d.F.map f by simp)

theorem descMap_seq (g : Mor (d.F X) (d.F Y)) (k : Mor (d.F Y) (d.F Z)) :
    r.descMap hG (g ≫ₐ k) = r.descMap hG g ≫ₐ r.descMap hG k := by
  obtain ⟨A, s, f, ws, h⟩ := r.roof g
  obtain ⟨B, t, a, wt, ha⟩ := r.roof (d.F.map f ≫ₐ k)
  have hk : d.F.map (t ≫ₐ f) ≫ₐ k = d.F.map a := by simpa
  have he : d.F.map (t ≫ₐ s) ≫ₐ g ≫ₐ k = d.F.map a := by
    rw [d.F.map_seq, Mor.seq_assoc, ← Mor.seq_assoc (d.F.map s), h, ha]
  apply (hG ws).cancel_left.mp
  rw [← Mor.seq_assoc _ _ (r.descMap hG k), r.descMap_spec hG h]
  apply (hG wt).cancel_left.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, ← G.map_seq, ← G.map_seq,
    r.descMap_spec hG hk, r.descMap_spec hG he]

theorem descMap_add (g k : Mor (d.F X) (d.F Y)) :
    r.descMap hG (g + k) = r.descMap hG g + r.descMap hG k := by
  obtain ⟨A, s, f, ws, h⟩ := r.roof g
  obtain ⟨B, t, a, wt, ha⟩ := r.roof (d.F.map s ≫ₐ k)
  have hg : d.F.map (t ≫ₐ s) ≫ₐ g = d.F.map (t ≫ₐ f) := by simp [h]
  have hk : d.F.map (t ≫ₐ s) ≫ₐ k = d.F.map a := by simpa
  have he : d.F.map (t ≫ₐ s) ≫ₐ (g + k) = d.F.map (t ≫ₐ f + a) := by
    rw [Mor.seq_add, hg, hk, d.F.map_add]
  apply (((hG wt).seq (hG ws)).cancel_left.mp)
  rw [← G.map_seq, Mor.seq_add, r.descMap_spec hG he, r.descMap_spec hG hg,
    r.descMap_spec hG hk, G.map_add]

end Desc

/-- Descended additive functor. Precomposing on objects gives the original object part by
definitional equality. -/
@[instance_reducible, expose] def desc (G : AF C D) (hG : G.Inverts W) : AF d.cat D where
  obj := G.obj
  map := r.descMap hG
  map_seq := r.descMap_seq hG
  map_aid X := (r.descMap_map hG (aid (C := C) X)).trans (G.map_aid X)
  map_add := r.descMap_add hG

theorem desc_map (G : AF C D) (hG : G.Inverts W) {X Y} (f : Mor X Y) :
    (r.desc G hG).map (d.F.map f) = G.map f := r.descMap_map hG f

/-- A naturality square for a fraction follows from squares for denominator and numerator. -/
theorem natural_step {P Q X Y X' Y' : D}
    {a : Mor X X'} {b : Mor Y Y'} {g : Mor X Y} {g' : Mor X' Y'}
    {s : Mor P X} {s' : Mor Q X'} {f : Mor P Y} {f' : Mor Q Y'} {c : Mor P Q}
    (hs : s.IsIso) (h : s ≫ₐ g = f) (h' : s' ≫ₐ g' = f')
    (ea : s ≫ₐ a = c ≫ₐ s') (eb : f ≫ₐ b = c ≫ₐ f') :
    g ≫ₐ b = a ≫ₐ g' := by
  apply hs.cancel_left.mp
  rw [← Mor.seq_assoc, h, ← Mor.seq_assoc, ea, Mor.seq_assoc, h', eb]

include r in
theorem natural (G H : AF d.cat D) (a : ∀ X, Mor (G X) (H X))
    (nat : ∀ {X Y} (f : Mor X Y), G.map (d.F.map f) ≫ₐ a _ = a _ ≫ₐ H.map (d.F.map f))
    {X Y} (g : Mor X Y) :
    G.map g ≫ₐ a _ = a _ ≫ₐ H.map g := by
  obtain ⟨_, s, f, ws, h⟩ := r.roof g
  exact natural_step (G.map_isIso (r.inverts ws))
    (by rw [← G.map_seq, h]) (by rw [← H.map_seq, h]) (nat s) (nat f)

end RightFrac

end Serre.Data

end OAI.NumberTheory.Langlands
