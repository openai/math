module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Changes

/-!
# Clean frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge

open _root_.OAI.NumberTheory.Langlands.Witt

section

variable {n : ℕ} {E R : Type} [NormedCommRing R]
  {x y : Gauge n E R} {b c : ℝ}

lemma Clean.mono (h : x.Clean b) (le : b ≤ c) : x.Clean c :=
  ⟨h.balanced, h.pole.mono le⟩

lemma Clean.inv (h : x.Clean b) : Clean x⁻¹ b :=
  ⟨h.balanced.inv, h.pole.inv⟩

lemma Clean.mul [IsUltrametricDist R] (hx : x.Clean b) (hy : y.Clean c) :
    Clean (x*y) (b+c) :=
  ⟨hx.balanced.mul hy.balanced, hx.pole.mul hy.pole⟩

lemma Clean.map {S : Type} [NormedCommRing S] (f : R →+* S)
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : x.Clean b) :
    Clean (map f x) b :=
  ⟨h.balanced.map f hf, h.pole.map f hf⟩

lemma balanced_map_iff {S : Type} [NormedCommRing S] (f : R →+* S)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (x : Gauge n E R) :
    (map f x).Balanced ↔ x.Balanced := by
  simp only [Balanced, ← map_inv, matrix_map, MatFamily.map_apply, ← RingHom.map_det, hf]

lemma clean_map_iff {S : Type} [NormedCommRing S] (f : R →+* S)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (x : Gauge n E R) (b : ℝ) :
    Clean (map f x) b ↔ x.Clean b := by

  constructor
  · exact fun h => ⟨(balanced_map_iff _ hf _).mp h.balanced,
      (pole_map_isometry _ hf ..).mp h.pole⟩
  · exact Clean.map _ (fun x => (hf x).le)

lemma Pole.clean [NormOneClass R] [IsUltrametricDist R] (h : x.Pole 0) : x.Clean 0 :=
  ⟨h.zero_balanced, h⟩

end

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

lemma clean_mf_of (x : Gauge n E R) :
    Clean (map MF.of x) 0 := (pole_mf_of _).clean

lemma clean_diag (s : Step n E) (t : Tag p K) : Clean (s.diag t.merZ) 0 := by
  rw [← t.of_z, ← Step.map_diag]
  exact clean_mf_of _

lemma clean_ofWB_iff (x : Gauge n E B) (b : ℝ) :
    Clean (map MF.ofWB x) b ↔ x.Clean b :=
  clean_map_iff _ MF.norm_ofWB _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {s : Step n E} {t : Tag p K}
  {X Y : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
  {f f' f'' : Gauge n E (MF p K)} {g g' : s.Edge t.mer} {b c : ℝ}

lemma Changes.pole (h : Changes g f f') (h₁ : f.Pole b) (h₂ : f'.Pole c) :
    (Edge.src g).Pole (b+c) := by
  rw [← Gauge.pole_ofWB, ← inv_mul_eq_iff_eq_mul.mpr h.eqn.symm]
  exact h₁.inv.mul h₂

lemma Changes.clean (h : Changes g f f') (h₁ : f.Clean b) (h₂ : f'.Clean c) :
    (Edge.src g).Clean (b+c) := by
  rw [← Gauge.clean_ofWB_iff, ← inv_mul_eq_iff_eq_mul.mpr h.eqn.symm]
  exact h₁.inv.mul h₂

lemma Adapts.changes (h : s.Adapts t f g) :
    ∃ f', Changes g f' f ∧ f'.Pole 0 :=
  ⟨_, by simp [Changes], h⟩

lemma Adapts.pole (h : s.Adapts t f g) (hf : f.Pole b) :
    (Edge.src g).Pole b := by
  obtain ⟨_,hg,hp⟩ := h.changes
  simpa using hg.pole hp hf

lemma Adapts.clean (h : s.Adapts t f g) (hf : f.Clean b) :
    (Edge.src g).Clean b := by
  obtain ⟨_,hg,hp⟩ := h.changes
  simpa using hg.clean hp.clean hf

lemma Changes.adapts_mul (h : Changes g f f') (ha : s.Adapts t f g') :
    s.Adapts t f' (g' * g) :=
  let ⟨_,hg,hp⟩ := ha.changes
  (hg.trans h).adapts hp

lemma Adapts.diff (h : s.Adapts t f g) (h' : s.Adapts t f g') :
    (Edge.src (g * g'⁻¹)).Pole 0 := by
  obtain ⟨_,hg,hp⟩ := h.changes
  obtain ⟨_,hg',hp'⟩ := h'.changes
  simpa using (hg.trans hg'.symm).pole hp hp'

end OAI.NumberTheory.Langlands.LatticeModifications.Step
