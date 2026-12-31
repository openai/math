module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Cap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.Vector

/-!
# Shadows: exact annular-to-finite transfer in the active window

No canonical digit projection on the completion is needed. Use density of raw
series and openness of all constraints. The integral cap of any admissible raw
series already represents its class modulo all tighter constraints having the
same cold/hot tails outside the active window. This works simultaneously on
two collars, so shadows commute with spanning.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands FF Witt OAI.NumberTheory.Langlands.Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

open Pricing Index Play Digit Digit Costume

variable [Theory] [WittData] {p : ℕ} [Fact p.Prime] {I : Type}

abbrev Sail (p : ℕ) [Fact p.Prime] (I : Type) (d : Deck) := Plane p (I → Bath p d)

variable (n : ℕ) {d e f : Deck}

def caps (x : I → Raw p) := fun i => cap n (x i)

abbrev inlay (d : Deck) : (I → A p) →ₗ[A p] I → Bath p d := embedVec p _

abbrev ship (d : Deck) : (I → Raw p) →ₗ[A p] I → Bath p d := hub (load d)

/-- Simultaneous constraints. -/
def bridge (l : d ≤ f) (r : e ≤ f) (X : Sail p I d) (Y : Sail p I e) : Sail p I f :=
  X.comap (hub (pour l)) ⊓ Y.comap (hub (pour r))

structure Shell (X Y : Sail p I d) : Prop where
  le : Y ≤ X
  small : IsOpen (Y : Set (I → Bath p d))
  ready : ∀ x, ship d x ∈ X → ∀ i, Ready n (x i)
  bare : ∀ x, ship d x ∈ X → ship d x - inlay d (caps n x) ∈ Y

@[simp] lemma hub_inlay (l : d ≤ f) (x : I → A p) :
    hub (pour l) (inlay f x) = inlay d x := hub_embedVec ..

@[simp] lemma hub_ship (l : d ≤ f) (x : I → Raw p) : hub (pour l) (ship f x) = ship d x :=
  funext fun _ => pour_load _ _

lemma inlay_bridge (l : d ≤ f) (r : e ≤ f) (X : Sail p I d) (Y : Sail p I e) (x) :
    inlay f x ∈ bridge l r X Y ↔ inlay d x ∈ X ∧ inlay e x ∈ Y := by simp [bridge]

variable {n} {X Y : Sail p I d}

lemma shell_bridge (l : d ≤ f) (r : e ≤ f) {U V : Sail p I e}
    (h : Shell n X Y) (k : Shell n U V) : Shell n (bridge l r X U) (bridge l r Y V) where
  le := inf_le_inf (Submodule.comap_mono h.le) (Submodule.comap_mono k.le)
  small := (h.small.preimage (hub_cont (continuous_pour l))).inter
    (k.small.preimage (hub_cont (continuous_pour r)))
  ready := by
    intro x hx
    simp [bridge] at hx
    exact h.ready x hx.1
  bare := by
    intro x hx
    simp [bridge] at hx ⊢
    exact ⟨h.bare x hx.1, k.bare x hx.2⟩

lemma Shell.squeeze (h : Shell n X Y) {U V : Sail p I d} (a : U ≤ X) (b : Y ≤ V) (k : V ≤ U) :
    Shell n U V where
  le := k
  small := V.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset (h.small.mem_nhds (show 0 ∈ Y from Y.zero_mem)) b)
  ready x g := h.ready x (a g)
  bare x g := b (h.bare x (a g))

lemma Shell.left (h : Shell n X Y) : Shell n X X := h.squeeze le_rfl h.le le_rfl
lemma Shell.right (h : Shell n X Y) : Shell n Y Y := h.squeeze h.le le_rfl le_rfl

lemma Shell.approx (h : Shell n X Y) {z} (hz : z ∈ X) :
    ∃ x, ship d x ∈ X ∧ z - ship d x ∈ Y := by
  have g : IsOpen {u | z - u ∈ Y} := h.small.preimage (continuous_const.sub continuous_id)
  obtain ⟨x, k⟩ := (hub_dense (dense_load _ _)).exists_mem_open g ⟨z, by simp⟩
  exact ⟨x, by simpa using X.sub_mem hz (h.le k), k⟩

lemma Shell.represent (h : Shell n X Y) {z} (hz : z ∈ X) : ∃ x, z - inlay d x ∈ Y := by
  obtain ⟨x, g, k⟩ := h.approx hz
  exact ⟨_, by simpa using Y.add_mem k (h.bare x g)⟩

lemma Shell.caps (h : Shell n X Y) {x} (hx : ship d x ∈ X) :
    inlay d (caps n x) ∈ X := by simpa using X.sub_mem hx (h.le (h.bare _ hx))

lemma Shell.bareTrim (h : Shell n X Y) {x} (hx : inlay d x ∈ X) :
    inlay d x - inlay d (trim n x) ∈ Y := by
  rw [show inlay d x = ship d (embedVec p _ x) from (hub_embedVec ..).symm] at hx ⊢
  exact h.bare _ hx

lemma Shell.trimmed (h : Shell n X Y) {x} (hx : inlay d x ∈ X) :
    inlay d (trim n x) ∈ X := by simpa using X.sub_mem hx (h.le (h.bareTrim hx))

variable [Fintype I] [DecidableEq I]

variable (n) in
def shadow (X : Sail p I d) : DRaw p (Vec p n I) :=
  (X.comap (inlay d)).map (mint n)

lemma mem_shadow {x} : x ∈ shadow n X ↔ ∃ y, inlay d y ∈ X ∧ mint n y = x := Iff.rfl

lemma mint_mem {x} (h : inlay d x ∈ X) : mint n x ∈ shadow n X := ⟨_, h, rfl⟩

lemma shadow_mono (h : X ≤ Y) : shadow n X ≤ shadow n Y :=
  Submodule.map_mono (Submodule.comap_mono h)

lemma Shell.shadow_trim (h : Shell n X Y) {x} (hx : mint n x ∈ shadow n X) :
    inlay d (trim n x) ∈ X := by
  obtain ⟨y, g, e⟩ := hx
  rw [←trim_congr e]
  exact h.trimmed g

lemma Shell.tight (h : Shell n X Y) {x} (hx : inlay d x ∈ X)
    (k : mint n x ∈ shadow n Y) : inlay d x ∈ Y := by
  simpa using Y.add_mem (h.bareTrim hx) (h.right.shadow_trim k)

lemma shadow_bridge (l : d ≤ f) (r : e ≤ f) {U V : Sail p I e}
    (h : Shell n X Y) (k : Shell n U V) :
    shadow n (bridge l r X U) = shadow n X ⊓ shadow n U := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, t⟩ := (inlay_bridge ..).mp hx
    exact ⟨mint_mem s, mint_mem t⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, g⟩
    exact mem_shadow.mpr ⟨_, (inlay_bridge ..).mpr ⟨h.trimmed hx, k.shadow_trim g⟩, mint_trim _⟩

lemma Shell.gap_eq [Laws] (h : Shell n X Y) :
    gap (shadow n X) (shadow n Y) = gap X Y := by
  unfold shadow
  rw [gap.image (Submodule.comap_mono h.le), gap.preimage _ h.le]
  · intro z hz
    obtain ⟨x, k⟩ := h.represent hz
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, k, by abel⟩
  · rintro x ⟨g, k⟩
    apply h.tight g
    rw [LinearMap.mem_ker.mp k]
    exact Submodule.zero_mem _

lemma bridge_gap [Laws] (l : d ≤ f) (r : e ≤ f) {U V : Sail p I e}
    (h : Shell n X Y) (k : Shell n U V) :
    gap (shadow n X ⊓ shadow n U) (shadow n Y ⊓ shadow n V) =
      gap (bridge l r X U) (bridge l r Y V) := by
  rw [←shadow_bridge l r h k, ←shadow_bridge l r h.right k.right, (shell_bridge l r h k).gap_eq]

lemma shadow_add (U : Plane p (I → A p)) (X : Sail p I d) :
    shadow n (U.map (inlay d) ⊔ X) = U.map (mint n) ⊔ shadow n X := by
  rw [shadow, gap.comap_conv, Submodule.map_sup]
  rfl

lemma shadow_shift (h : Shell n X Y) {Z : Sail p I d} {q : ℚ} (g : 0 ≤ q)
    (plus : ∀ z ∈ X, load d (orb p 0 q) • z ∈ Z)
    (minus : ∀ z ∈ Z, load d (orb p 0 (-q)) • z ∈ X) :
    shadow n Z = qshift q (shadow n X) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    let y := orb p 0 (-q) • embedVec p (Raw p) x
    have hy : ship d y ∈ X := by
      unfold y ship
      rw [hub_smul, hub_embedVec]
      exact minus _ hx
    have r : boxBracket p q • caps n y = trim n x := by
      funext i
      change _ * cap n (y i) = _
      rw [←cap_bracket (h.ready _ hy i) q g]
      unfold y
      rw [Pi.smul_apply, smul_eq_mul, ←mul_assoc, orb_mul]
      simp
      rfl
    refine ⟨_, mint_mem (h.caps hy), ?_⟩
    rw [qmul_of_nonneg g, ←map_smul, r, mint_trim]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [qmul_of_nonneg g, ←map_smul]
    apply mint_mem
    have f : load d (orb p 0 q) = algebraMap _ (Bath p d) (boxBracket p q) := by
      rw [←drop_bracket q g]
      exact AlgHom.commutes ..
    rw [map_smul, ←algebraMap_smul (Bath p d), ←f]
    exact plus _ hx

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
