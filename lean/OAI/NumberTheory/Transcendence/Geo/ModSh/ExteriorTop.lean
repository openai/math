module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basis

/-!
# Exterior powers on ringed spaces

Regularity and vector bundle criteria.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.ModSh

open Wedge (wedge)
open Set

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X} {n : ℕ}

lemma regAt_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegAt x (v i)) :
    (M.exterior n).RegAt x (fun y ↦ wedge (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regAt hv

lemma regOn_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegOn U (v i)) :
    (M.exterior n).RegOn U (fun y ↦ wedge (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regOn hv

lemma exterior_apply_regAt (N : ModSh R) (u : ∀ y, Wedge (R y) n (M y) →ₗ[R y] N y)
    (h : ∀ v : Fin n → M.Raw, (∀ i, M.RegAt x (v i)) →
      N.RegAt x (fun y ↦ u y (wedge (R y) n (fun i ↦ v i y))))
    {s : (M.exterior n).Raw} (hs : (M.exterior n).RegAt x s) :
    N.RegAt x (fun y ↦ u y (s y)) :=
  (M.generates_wedge n).apply_regAt N u (fun _ hv ↦ h _ (regAt_pi_iff.mp hv)) hs
lemma HomRegOn.exterior {f : ∀ y, M y →ₗ[R y] N y} (hf : M.HomRegOn N U f) (n : ℕ) :
    (M.exterior n).HomRegOn (N.exterior n) U (fun y ↦ Wedge.map n (f y)) :=
  fun _ hx _ ↦ exterior_apply_regAt _ _ fun v hv ↦ by
    simp only [Wedge.map_wedge]
    exact regAt_wedge N (fun i ↦ hf hx (hv i))

lemma HomRegAt.exterior {f : ∀ y, M y →ₗ[R y] N y} (hf : M.HomRegAt N x f) (n : ℕ) :
    (M.exterior n).HomRegAt (N.exterior n) x (fun y ↦ Wedge.map n (f y)) :=
  Filter.Eventually.mono hf fun _ h _ ↦ exterior_apply_regAt _ _ fun v hv ↦ by
    simp only [Wedge.map_wedge]
    exact regAt_wedge N (fun i ↦ h (hv i))

variable {ι : Type*}

lemma FreeOn.exterior (h : M.FreeOn U ι) (n : ℕ) :
    (M.exterior n).FreeOn U (powersetCard ι n) := by
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  obtain ⟨v, hv, b⟩ := freeOn_iff_basis.mp h
  refine freeOn_iff_basis.mpr ⟨_, fun s ↦ regOn_wedge M
    (fun i ↦ hv (powersetCard.ofFinEmbEquiv.symm s i)), fun y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := b y hy
  exact ⟨Wedge.basis n c, fun s ↦ by simp [Wedge.basis_apply, Function.comp_def, hc]⟩
lemma FreeAt.exterior (h : M.FreeAt x ι) (n : ℕ) :
    (M.exterior n).FreeAt x (powersetCard ι n) := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨U, hu, h.exterior n⟩

lemma VBAt.exterior (h : M.VBAt x) (n : ℕ) : (M.exterior n).VBAt x := by
  obtain ⟨ι, hι, h⟩ := h
  exact (h.exterior n).vbAt

lemma VB.exterior (h : M.VB) (n : ℕ) : (M.exterior n).VB :=
  fun x ↦ (h x).exterior n

lemma VBOfRank.exterior {a : ℕ} (h : M.VBOfRank a) (n : ℕ) :
    (M.exterior n).VBOfRank (a.choose n) :=
  vbOfRank_of_freeAt (fun x ↦ (h x).exterior n) (by rw [powersetCard.card, Nat.card_fin])

lemma VBOfRank.exterior_top (h : M.VBOfRank n) : (M.exterior n).VBOfRank 1 := by
  simpa using h.exterior n

end OAI.NumberTheory.Transcendence.ModSh
