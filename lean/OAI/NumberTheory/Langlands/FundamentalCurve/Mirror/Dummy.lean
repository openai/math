module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Dummy.Hyperbolic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Traction

/-! Change of gauge for markers.

Shear a hyperbolic dummy's coordinates by (0,T a). Here
T is any label rate. The resulting passive operator can be given
width -T. Ratios of earlier to later shear along probes shift the
curve twists (`Retunes`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
namespace Dummy

open ED Code Torsion
open Matrix
open scoped Ac Space

variable [Phases] [PhaseLaws] {d : Type} [Fintype d] [DecidableEq d]
variable {T : Matrix d d ℤ} (h : T.IsSymm)

def u (a : d → P) (p : D d → P) :=
  (badge d).c p * (gauge h).choose (a-x p)

lemma u_ne (a p) : u h a p ≠ 0 :=
  mul_ne_zero ((badge d).ne _) ((gauge h).choose_spec.1 _)

/-- Change in shear parameter by periods (while moving the grid point too). -/
lemma u_add (a p) {l} (hl : Periods l) :
    u h (a+l) (p + W T l) = deck T 0 l a * u h a p := by
  rw [u, map_add, x_W, add_zero, add_sub_right_comm,
    (gauge h).choose_spec.2 _ _ hl,
    (badge d).cocycle _ (periods T hl),
    show (badge d).B = H from rfl, deck_W _ _ _ h, u]
  simp only [deck, add_zero, mulVec_sub, pairing_sub_right]
  field_simp [pairing_ne]


/-- Change in grid point by periods. Multiplier only depends on x p and
underlying unsheared address. -/
lemma u_period (a p) {l} (hl : Periods l) :
    u h a (p+l) =
      (deck H 0 l (p-W T a) * deck T 0 (-x l) (-x p)) * u h a p := by
  have hx : Periods (x l) := fun i => hl _
  rw [u, (badge d).cocycle p hl, map_add, sub_add_eq_sub_sub, sub_eq_add_neg _ (x l),
    (gauge h).choose_spec.2 _ _ hx.neg, u, show (badge d).B = H from rfl]
  simp only [deck, add_zero, mulVec_sub, mulVec_neg, pairing_neg_left,
    pairing_neg_right, pairing_sub_right, pairing_W]
  field_simp [pairing_ne]

def weight (a b : d → P) (r : D d → DeckMod) :=
  u h a (origin r) / u h b (origin r + W T (b-a))

lemma weight_red (a b p) :
    weight h a b (redV p) = u h a p / u h b (p + W T (b-a)) := by
  obtain ⟨l, hl, hp⟩ := redV_eq (red_origin (redV p)).symm
  rw [weight, hp, add_right_comm p l, u_period _ _ _ hl, u_period _ _ _ hl, map_add, x_W,
    add_zero, show p + W T (b-a) - W T b = p - W T a by rw [map_sub]; abel]
  exact mul_div_mul_left _ _ (mul_ne_zero (deck_ne _ _ _ _) (deck_ne _ _ _ _))



variable {C : Ac} [Space C] {X : C} (g : Grid (D d → DeckMod) X)

@[instance_reducible] def tile : Tile (d → ℤ) X :=
  ⟨badge d, g⟩

def slide (a b : d → P) : Mor X X := g.move (redV (W T (b-a))) (weight h a b)

lemma slide_refl (a) : slide h g a a = aid X := by
  have : weight h a a = 1 := by funext; simp [weight, u_ne]
  simp [slide, this]

lemma slide_slide (a b c) : slide h g a b ≫ₐ slide h g b c = slide h g a c := by
  have hs : W T (b-a) + W T (c-b) = W T (c-a) := by simp only [map_sub]; abel
  rw [slide, slide, slide, Grid.move_move, ← map_add, hs]
  congr 1
  funext r
  obtain ⟨p, rfl⟩ := redV_onto r
  rw [← map_add, weight_red, weight_red, weight_red, add_assoc, hs]
  field_simp [u_ne]

lemma slide_period (a b) {l} (hl : Periods l) :
    slide h g a (b+l) = (deck T 0 l b)⁻¹ • slide h g a b := by
  have : weight h a (b+l) = (deck T 0 l b)⁻¹ • weight h a b := by
    funext
    rw [Pi.smul_apply, weight, weight, add_sub_right_comm, map_add, ← add_assoc,
      u_add _ _ _ hl, smul_eq_mul]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  simp [slide, this, add_sub_right_comm, redV_zero.mpr (periods T hl), Grid.move]


lemma retunes (p a b) :
    (tile g).Retunes p (twist T 0 p (b-a))
      (fun s => slide h g (along p a s) (along p b s)) := by
  have he (a b s) : along p b s - along p a s = b-a := by simp [along]
  refine ⟨W T (b-a), fun s => weight h (along p a s) (along p b s), tw ..,
    fun s => by dsimp only; rw [slide, he]; rfl, ?_⟩
  intro q
  refine ⟨(gauge h).choose (a-x q) / (gauge h).choose (b-x q), fun s => ?_⟩
  have hp : (badge d).path p (q + W T (b-a)) s =
      (badge d).path p q s + W T (b-a) := add_right_comm ..
  dsimp only [tile]
  rw [weight_red, he, u, u, map_add, x_W, add_zero, x_path, he, he, hp]
  field_simp [(badge d).ne, (gauge h).choose_spec.1]



def drum (n : ℤ) : Tile (d → ℤ) X :=
  (tile g).pre (n • AddMonoidHom.id _)

lemma traction (n : ℤ) : Traction (drum g n) n T (slide h g) where
  same := slide_refl h g
  seq := slide_slide h g
  line a p b s l hl := by
    rw [← deck_along _ _ _ _ hl, along_add]
    exact slide_period _ _ _ _ ((Periods.of_vp _).smul hl)
  retunes p a b := by
    unfold drum
    apply Tile.Retunes.pre
    rw [AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
    have he (s : P) : s • vp (n • p) = (n*s) • vp p := by
      rw [vp_smul, smul_comm, ← smul_assoc, zsmul_eq_mul]
    have tw' : twist T 0 (n • p) (b-a) = n*twist T 0 p (b-a) := by
      rw [twist, twist, vp_smul, smul_dotProduct, zsmul_eq_mul]
    simpa only [Slider.path, along, he, tw'] using retunes h g (n • p) a b

end Dummy

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
