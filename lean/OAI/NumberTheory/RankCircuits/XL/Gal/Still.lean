module

public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import OAI.NumberTheory.RankCircuits.XL.Gal.Smooth
public import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


namespace Still

variable {p q : Nat.Primes} {r : LRes p q} {b : Gauge r}
  {d e : GLoc q → Mat (ZMod p)}

lemma inv {P : GLoc q → Prop} (closed : IsClosed {g | P g}) (one : P 1)
    (mul : ∀ g h, P g → P h → P (g*h))
    {g} (hg : P g) : P g⁻¹ := by
  have pow (n : ℕ) : P (g^n) := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hg
  have mem : g⁻¹ ∈ closure (Set.range (g^· : ℕ → GLoc q)) := by
    rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨-1,zpow_neg_one g⟩
  exact closure_minimal (Set.range_subset_iff.mpr pow) closed mem

private def subgroup {P : GLoc q → Prop} (closed : IsClosed {g | P g}) (one : P 1)
    (mul : ∀ g h, P g → P h → P (g*h)) : Subgroup (GLoc q) where
  carrier := {g | P g}
  one_mem' := one
  mul_mem' := mul _ _
  inv_mem' := inv closed one mul

lemma inertia_ind (P : GLoc q → Prop) (w : ∀ g ∈ wild q, P g)
    (t : P (tau q)) (closed : IsClosed {g | P g})
    (mul : ∀ g h, P g → P h → P (g*h)) :
    ∀ g ∈ inertia q, P g :=
  fun _ hg => inertia_generates q (subgroup closed (w 1 (one_mem _)) mul)
    closed (fun _ => w _) t hg

lemma gloc_ind (P : GLoc q → Prop) (w : ∀ g ∈ wild q, P g)
    (t : P (tau q)) (f : P (frob q)) (closed : IsClosed {g | P g})
    (mul : ∀ g h, P g → P h → P (g*h)) :
    ∀ g, P g :=
  fun g => (gloc_generates q (subgroup closed (w 1 (one_mem _)) mul)
    closed (fun _ => w _) t f).ge (Subgroup.mem_top g)

lemma jet_ext (hd : r.Jet d) (he : r.Jet e)
    (w : ∀ g ∈ wild q, d g = e g)
    (t : d (tau q) = e (tau q)) (f : d (frob q) = e (frob q)) :
    d = e := by
  apply funext
  exact gloc_ind _ w t f (isClosed_eq hd.continuous he.continuous)
    (fun _ _ a b => by rw [hd.mul, he.mul, a, b])

/-- The inertia invariants. -/
def calm (r : LRes p q) : Submodule (ZMod p) (sl p) where
  carrier := {x | ∀ g ∈ inertia q, r.adj g x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  smul_mem' a x hx g hg := by rw [map_smul, hx g hg]

lemma calm_swing (x : calm r) {g} (hg : g ∈ inertia q) :
    r.swing x.val g = 0 := by
  rw [r.swing_def, r.motion_apply, ← r.adj_val_mul, x.property g hg, sub_self]

def Unram (d : GLoc q → Mat (ZMod p)) : Prop :=
  ∀ g ∈ inertia q, d g = 0

lemma unram_coc (hd : r.Jet d) (hu : Unram d) {g} (hg : g ∈ inertia q) : hd.coc g = 0 :=
  Subtype.ext (by rw [hd.coc_val, hu _ hg, zero_mul]; rfl)

lemma unram_calm (hd : r.Jet d) (hu : Unram d) (g : GLoc q) :
    hd.coc g ∈ calm r := by
  intro i hi
  have hm : g⁻¹ * i * g ∈ inertia q := Subgroup.Normal.conj_mem' inferInstance i hi g
  calc
    _ = hd.coc (i*g) := by rw [hd.coc_mul, unram_coc hd hu hi, zero_add]
    _ = hd.coc (g*(g⁻¹ * i * g)) := by rw [← mul_assoc, mul_inv_cancel_left]
    _ = _ := by rw [hd.coc_mul, unram_coc hd hu hm, map_zero, add_zero]

lemma unram_ext (hd : r.Jet d) (hu : Unram d) (he : r.Jet e) (hv : Unram e)
    (h : hd.coc (frob q) = he.coc (frob q)) : d = e := by
  have I g (hg : g ∈ inertia q) : d g = e g := (hu g hg).trans (hv g hg).symm
  exact jet_ext hd he (fun g hg => I g (wild_le_inertia q hg)) (I _ (tau_mem q))
    (by rw [← hd.coc_mul_rho, h, he.coc_mul_rho])

/-- Inner on inertia. -/
def Fixed (r : LRes p q) (d : GLoc q → Mat (ZMod p)) : Prop :=
  ∃ t, ∀ g ∈ inertia q, d g = r.swing t g

set_option backward.isDefEq.respectTransparency false in
set_option backward.inferInstanceAs.wrap.reuseSubInstances false in
set_option maxHeartbeats 1200000 in
lemma count (hb : b.Sharp) (c)
    (h : ∀ d ∈ b.spray c, Fixed r d) :
    Thin p r.h0 (b.spray c) := by
  let incl : ↥r.fixSl →ₗ[ZMod p] ↥(sl p) := Submodule.subtype r.fixSl
  have hker : incl.ker = ⊥ := Submodule.ker_subtype r.fixSl
  have inv : ∃ π : ↥(sl p) →ₗ[ZMod p] ↥r.fixSl, π.comp incl = LinearMap.id := by
    exact @LinearMap.exists_leftInverse_of_injective (ZMod p) (↥r.fixSl) (↥(sl p))
      inferInstance inferInstance inferInstance inferInstance inferInstance incl hker
  obtain ⟨π, hp⟩ := inv
  choose t ht using fun d : b.spray c => h d.val d.property
  let X := b.spray c × calm r
  let w (x : X) := x.2.val - t x.1
  let m (x : X) := x.1.val + r.swing (w x)
  have hm (x) : r.Jet (m x) :=
    r.tangent.add_mem (b.spray_le c x.1.property) (r.swing_jet _)
  have hu (x) : Unram (m x) := by
    intro g hg
    dsimp only [m,w]
    rw [Pi.add_apply, map_sub, Pi.sub_apply, ht x.1 g hg, calm_swing x.2 hg]
    abel
  let Y := r.fixSl × calm r
  let f (x : X) : Y := (π (w x), ⟨_, unram_calm (hm x) (hu x) (frob q)⟩)
  have inj : Function.Injective f := by
    intro x y he
    have hpw : π (w x) = π (w y) := congrArg Prod.fst he
    have eq := unram_ext (hm x) (hu x) (hm y) (hu y) (congrArg (fun z => z.2.val) he)
    have e : (x.1, r.swing.rangeRestrict (w x)) = (y.1, r.swing.rangeRestrict (w y)) :=
      hb.add_inj c eq
    have e1 := congrArg Prod.fst e
    have e2 : r.swing (w x) = r.swing (w y) := congrArg (fun z => z.2.val) e
    have hz : w x - w y ∈ r.fixSl := by
      rw [← r.swing_ker, LinearMap.mem_ker, map_sub, e2, sub_self]
    have ez : (⟨_,hz⟩ : r.fixSl) = 0 := by
      rw [← LinearMap.id_apply (R := ZMod p) (⟨_,hz⟩ : r.fixSl), ← hp]
      change π (w x - w y) = 0
      rw [map_sub, hpw, sub_self]
    have ew : w x = w y := sub_eq_zero.mp (congrArg Subtype.val ez)
    dsimp only [w] at ew
    change x.1 = y.1 at e1
    rw [e1] at ew
    exact Prod.ext e1 (Subtype.ext (sub_left_inj.mp ew))
  have hbnd : Thin p (r.h0 + Module.finrank (ZMod p) (calm r)) Y :=
    ⟨inferInstance, le_of_eq (by
      rw [pow_add, Resid.h0]
      exact (Nat.card_prod _ _).trans
        (congrArg₂ (· * ·) (Thin.card_module p ↥r.fixSl) (Thin.card_module p ↥(calm r))))⟩
  exact (hbnd.inj _ inj).cancel (Thin.card_module p _).ge le_rfl

lemma chart (hne : q ≠ p) (hb : b.Sharp) (c)
    (h : ∀ d ∈ b.spray c, Fixed r d) :
    Nonempty (Chart b c) := by
  apply b.chart_smooth
  rw [ite_eq_right hne, add_zero]
  exact count hb c h

theorem ur_chart (hne : q ≠ p) (hb : b.Sharp) :
    Nonempty (Chart b {V | V.Ur}) := by
  apply chart hne hb
  intro d hd
  obtain ⟨_, _, z, hz, T, rfl⟩ := b.mem_spray.mp hd
  refine ⟨0, fun g hg => ?_⟩
  rw [map_zero]
  exact (T.jet_tick g).match_d T.mat_one (fun i => (b.slice_ur _).mpr (hz i) g hg)

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
