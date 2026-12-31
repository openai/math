module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Center

/-!
# A lattice group of translations

For any prescribed commuting family of centered automorphisms,
we can fit them into an abelian lattice group acting on the
lattice, so that evaluation at any given point is a lattice embedding.
We use double centralization, so that all the needed operations
automatically preserve the commutation relations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

variable {L : Type*} [Lattice L] [Ranked L] [Window L]

/-- Centered double-centralizing automorphisms, written additively. -/
@[ext] structure Translations (S : Set (L ≃o L)) where
  act : L ≃o L
  center : Center act
  comm (g) : Center g → g ∈ S → Commute g act
  double (g) : Center g → (∀ h, Center h → h ∈ S → Commute h g) → Commute g act

-- We'll typically include all rolls in S.

namespace Translations

variable {S : Set (L ≃o L)}

/-- The inclusion of centered generators. -/
def ofMem (g) (hg : g ∈ S) (hc : Center g) (h : ∀ j, j ∈ S → Commute j g) :
    Translations S :=
  ⟨g, hc, fun _ _ => h _, fun _ _ k => (k g hc hg).symm⟩

theorem commute (a b : Translations S) : Commute a.act b.act :=
  b.double _ a.center a.comm

instance : Zero (Translations S) :=
  ⟨1, Center.one, fun _ _ _ => Commute.one_right _, fun _ _ _ => Commute.one_right _⟩

instance : Neg (Translations S) :=
  ⟨fun a => ⟨a.act⁻¹, a.center.inv, fun _ c h => (a.comm _ c h).inv_right,
    fun _ c h => (a.double _ c h).inv_right⟩⟩

instance : Add (Translations S) :=
  ⟨fun a b => ⟨a.act * b.act, a.center.mul b.center (commute a b),
    fun _ c h => (a.comm _ c h).mul_right (b.comm _ c h),
    fun _ c h => (a.double _ c h).mul_right (b.double _ c h)⟩⟩

instance : AddCommGroup (Translations S) where
  add_assoc _ _ _ := Translations.ext (mul_assoc ..)
  zero_add _ := Translations.ext (one_mul _)
  add_zero _ := Translations.ext (mul_one _)
  add_comm a b := Translations.ext (commute a b).eq
  neg_add_cancel _ := Translations.ext (inv_mul_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem zero_act (x : L) : (0 : Translations S).act x = x := rfl
theorem neg_act (a : Translations S) : (-a).act = a.act⁻¹ := rfl
theorem add_act (a b : Translations S) (x) : (a+b).act x = a.act (b.act x) := rfl

def pos (a : Translations S) : Translations S :=
  ⟨a.center.pos, a.center.center_pos,
    fun _ c h => a.center.commute_pos (a.comm _ c h),
    fun _ c h => a.center.commute_pos (a.double _ c h)⟩

instance : Max (Translations S) :=
  ⟨fun a b => a + pos (-a+b)⟩

instance : Min (Translations S) :=
  ⟨fun a b => a + -pos (-b+a)⟩

theorem sup_act (a b : Translations S) (x) : (a ⊔ b).act x = a.act x ⊔ b.act x := by
  change a.act (x ⊔ a.act⁻¹ (b.act x)) = _
  rw [map_sup, RelIso.apply_inv_self]

theorem inf_act (a b : Translations S) (x) : (a ⊓ b).act x = a.act x ⊓ b.act x := by
  change a.act (x ⊓ (b.act⁻¹ * a.act)⁻¹ x) = _
  rw [map_inf,mul_inv_rev, inv_inv, RelIso.mul_apply, RelIso.apply_inv_self]

instance : Lattice (Translations S) where
  le a b := ∀ x, a.act x ≤ b.act x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k x := (h x).trans (k x)
  le_antisymm _ _ h k := by ext x; exact le_antisymm (h x) (k x)
  sup := max
  inf := min
  le_sup_left a b x := (sup_act a b x).symm ▸ le_sup_left
  le_sup_right a b x := (sup_act a b x).symm ▸ le_sup_right
  inf_le_left a b x := (inf_act a b x).symm ▸ inf_le_left
  inf_le_right a b x := (inf_act a b x).symm ▸ inf_le_right
  sup_le _ _ _ h k x := (sup_act ..).trans_le (sup_le (h x) (k x))
  le_inf _ _ _ h k x := (le_inf (h x) (k x)).trans_eq (inf_act ..).symm

instance : AddLeftMono (Translations S) :=
  ⟨fun a _ _ h x => a.act.monotone (h x)⟩

theorem le_iff (a b : Translations S) (x) :
    a ≤ b ↔ a.act x ≤ b.act x := by
  refine ⟨fun h => h x, fun h y => ?_⟩
  rw [← (b.act⁻¹).le_iff_le, RelIso.inv_apply_self] at h ⊢
  exact (-b+a).center.le_of_le x y h

theorem commute_roll (g : L ≃o L) (hg : Center g) (t) : Commute g (roll t) := by
  unfold Commute SemiconjBy
  ext x
  exact hg.maps_roll x t

/-- Scalar translations. -/
def constant (S : Set (L ≃o L)) : ℝ →+ Translations S where
  toFun t := ⟨roll t, Center.center_roll t,
    fun g c _ => commute_roll g c t,
    fun g c _ => commute_roll g c t⟩
  map_zero' := by ext x; exact roll_zero _
  map_add' a b := by ext x; exact (roll_roll ..).symm

theorem constant_act (t) (x) : (constant S t).act x = roll t x := rfl

/-- Valuation as a state. -/
def value (S : Set (L ≃o L)) (x : L) : Translations S →+ ℝ where
  toFun a := rk (a.act x) - rk x
  map_zero' := sub_self _
  map_add' a b := by rw [add_act, a.center.rk_translation x (b.act x), sub_add_sub_cancel]

end Translations
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
