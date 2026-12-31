module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Shadow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Pots

/-!
# Diagonal sails and their pot shadows
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands FF Witt OAI.NumberTheory.Langlands.Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

open Pricing Index Play Digit Digit Costume

variable [Theory] [WittData] {p : ℕ} [Fact p.Prime] {I : Type}

open Studio
variable (n : ℕ) (t : Taper) (a : Aim) (v : ℝ) (c : I → Shade)

variable (p) in
def canvas : Sail p I (a.collar t) := cells fun i => cord p n t a v (c i)

variable (p I) in
abbrev lining := canvas (I:=I) p n t a v (fun _ => 2)

variable {n t a v c}

lemma mem_canvas {z} : z ∈ canvas p n t a v c ↔ ∀ i, z i ∈ cord p n t a v (c i) :=
  mem_cells

lemma canvas_ship {x} : ship _ x ∈ canvas p n t a v c ↔ ∀ i, Fine n t a v (c i) (x i) := by
  simp [mem_canvas, ship, load_mem_cord]

lemma canvas_shade {b} (h : b ≤ c) : canvas p n t a v c ≤ canvas p n t a v b :=
  cells_mono fun i => cord.shade (h i)

lemma lining_le : lining p I n t a v ≤ canvas p n t a v c :=
  canvas_shade fun _ => Fin.le_last _

lemma canvas_cold : canvas p n t a v c ≤ canvas p n t a v (fun _ => 0) :=
  canvas_shade fun _ => Fin.zero_le _

lemma canvas_tiny {z} (h : ∀ i, ‖z i‖ ≤ pRad p (n + v / a.s + t.D)) :
    z ∈ canvas p n t a v c :=
  mem_canvas.mpr fun i => cord.tiny (h i)

variable [Fintype I]

lemma canvas_open : IsOpen (canvas p n t a v c : Set (I → Bath p (a.collar t))) := by
  simp only [canvas, cells]
  exact isOpen_set_pi (Set.toFinite _) (fun _ _ => cord.isOpen)

lemma shell_canvas (g : 0 ≤ v) :
    Shell n (canvas p n t a v c) (lining p I n t a v) where
  le := lining_le
  small := canvas_open
  ready _ h i := (canvas_ship.mp h i).ready g
  bare x h := by
    rw [show inlay _ (caps n x) = ship (a.collar t) (embedVec p _ (caps n x)) from
      (hub_embedVec ..).symm, ←map_sub]
    exact canvas_ship.mpr fun i => (canvas_ship.mp h i).bare g _

section Stakes
omit [Theory] [WittData] [Fintype I]

variable (n t a)

def mark (b : Shade) (j : Fin n) : ℚ :=
  (tension_rational n t a b (v:=0) ⟨0, by simp⟩ j).choose

lemma mark_cast (b : Shade) (j : Fin n) :
    (mark n t a b j : ℝ) = tension n t a 0 b j :=
  (tension_rational n t a b (v:=0) ⟨0, by simp⟩ j).choose_spec.symm

lemma mark_nonneg (b : Shade) (j : Fin n) : 0 ≤ mark n t a b j := by
  apply Rat.cast_nonneg (K:=ℝ) |>.mp
  rw [mark_cast]
  exact tension_fin ..

variable [DecidableEq I] (p c)

def stake (k : I × Fin n) : I → A p :=
  Pi.single k.1 (chip p k.2 (mark n t a (c k.1) k.2))

def stakes : Plane p (I → A p) :=
  Submodule.span _ (Set.range (stake p n t a c))
end Stakes

variable [DecidableEq I]

omit [Fintype I] in
lemma stake_mem (k) : inlay _ (stake p n t a c k) ∈ canvas p n t a 0 c := by
  rcases k with ⟨i, j⟩
  rw [mem_canvas]
  intro r
  rw [inlay, embedVec_apply, stake]
  by_cases g : r = i
  · subst r
    rw [Pi.single_eq_same]
    let y := chip p j (mark n t a (c i) j)
    change algebraMap _ _ y ∈ _
    rw [show algebraMap _ _ y = load (a.collar t) (dropIn y) from (AlgHom.commutes ..).symm]
    rw [load_mem_cord, drop_chip _ _ (mark_nonneg ..)]
    exact Fine.orb_mem _ _ (mark_cast ..).ge
  · simp [g]

omit [Fintype I] in
lemma stakes_le : (stakes p n t a c).map (inlay _) ≤ canvas p n t a 0 c := by
  rw [stakes, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact stake_mem k

omit [Theory] [WittData] in
lemma stakes_pot : (stakes p n t a c).map (mint n) = pot p n t c a.s := by
  have g := gen (p:=p) n (fun i => mark n t a (c i)) (fun _ _ => mark_nonneg ..)
  simp [mark_cast, tension] at g
  rw [stakes, Submodule.map_span, ←Set.range_comp, pot, g]
  rfl

lemma caps_stakes {x} (h : ship _ x ∈ canvas p n t a 0 c) : caps n x ∈ stakes p n t a c := by
  rw [←Finset.univ_sum_single (caps n x)]
  apply Submodule.sum_mem
  intro i _
  rw [caps, cap]
  have k : (Pi.single i (∑ j : Fin n, bead (x i) j) : I → A p) = ∑ j : Fin n, Pi.single i (bead (x i) j) :=
    map_sum (AddMonoidHom.single _ i) _ _
  rw [k]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨y, e⟩ := (canvas_ship.mp h i).bead_dvd le_rfl j _ (mark_cast ..)
  rw [e, mul_comm, ←smul_eq_mul, Pi.single_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(i, j), rfl⟩

theorem shadow_canvas : shadow n (canvas p n t a 0 c) = pot p n t c a.s := by
  rw [←stakes_pot]
  apply le_antisymm
  · rintro _ ⟨x, h, rfl⟩
    have hx : ship _ (embedVec p _ x) ∈ canvas p n t a 0 c := by
      rw [ship, hub_embedVec]
      exact h
    exact ⟨trim n x, caps_stakes hx, mint_trim _⟩
  · rintro _ ⟨x, h, rfl⟩
    exact mint_mem (stakes_le ⟨x, h, rfl⟩)

theorem canvas_gen :
    canvas p n t a 0 c = (stakes p n t a c).map (inlay _) ⊔ lining p I n t a 0 := by
  refine le_antisymm ?_ (sup_le stakes_le lining_le)
  intro z h
  obtain ⟨x, hx, k⟩ := (shell_canvas le_rfl).approx h
  refine Submodule.mem_sup.mpr ⟨_, ⟨_, caps_stakes hx, rfl⟩, _, ?_, add_sub_cancel ..⟩
  simpa using (lining p I n t a 0).add_mem k ((shell_canvas le_rfl).bare _ hx)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
