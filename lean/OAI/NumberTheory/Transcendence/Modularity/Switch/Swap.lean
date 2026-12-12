module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Sign

/-!
# Absolute irreducibility mod two from a cubic

Suppose a short cubic has roots indexed equivariantly by nonzero vectors.
We use absence of rational roots, and a sign change (on the square root
of discriminant) in the target normal subgroup. Then there is a swap
in this subgroup, and thus by conjugation all swaps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Switch

open Arith Arith.Local Matrix

/-- Matrix action as linear equivalence. -/
def act {G R : Type*} [Monoid G] [CommRing R] (ρ : GR G R) (g : G) :
    (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
  (GeneralLinearGroup.toLin (ρ g)).toLinearEquiv

lemma act_apply {G R : Type*} [Monoid G] [CommRing R] (ρ : GR G R) (g : G) (x : Fin 2 → R) :
    act ρ g x = (ρ g).val *ᵥ x := rfl

lemma act_mul {G R : Type*} [Monoid G] [CommRing R] (ρ : GR G R) (g k : G) (x : Fin 2 → R) :
    act ρ (g*k) x = act ρ g (act ρ k x) := by simp [act_apply,mulVec_mulVec]

namespace Swap

abbrev V := Fin 2 → ZMod p₂

structure Cubic (ρ : Res p₂) (a b : ℚ) where
  root (x : V) : qbar
  eqn {x : V} : x ≠ 0 → root x^3 - 3*a*root x + 2*b = 0
  ne {x y : V} : x ≠ 0 → y ≠ 0 → x ≠ y → root x ≠ root y
  gal (g : GQ) {x : V} : x ≠ 0 → g (root x) = root (act ρ g x)

def u : V := ![1,0]
def v : V := ![0,1]
def w : V := u+v

lemma hu : u ≠ 0 := by decide
lemma hv : v ≠ 0 := by decide
lemma hw : w ≠ 0 := by decide

namespace Cubic

variable {ρ : Res p₂} {a b : ℚ} (c : Cubic ρ a b)

def sign : qbar := 4 * (c.root u - c.root v) * (c.root v - c.root w) * (c.root w - c.root u)

lemma sign_sq : c.sign ^ 2 = dis a b := by
  have := c.eqn hu
  have := c.eqn hv
  have := c.eqn hw
  have := c.ne hu hv (by decide)
  have := c.ne hv hw (by decide)
  have := c.ne hw hu (by decide)
  rw [dis,sign]
  push_cast
  grobner


include c

lemma moves (h : SThree a b) {x : V} (hx : x ≠ 0) : ∃ g, act ρ g x ≠ x := by
  by_contra! n
  obtain ⟨q,hq⟩ := Signs.rational (c.root x) (by intro g; rw [c.gal g hx,n])
  have e := c.eqn hx
  rw [← hq] at e
  apply h.noRoot q
  exact_mod_cast e

lemma trans (h : SThree a b) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g, act ρ g x = y := by
  by_contra! n
  have xy : x ≠ y := by simpa [act_apply] using n 1
  have apart (g k : GQ) : act ρ g x ≠ act ρ k y := by
    intro e
    apply n (k⁻¹*g)
    rw [act_mul,e,←act_mul]
    simp [act_apply]
  obtain ⟨g,hg⟩ := c.moves h hx
  obtain ⟨k,hk⟩ := c.moves h hy
  have aux : ∀ x y z : V, x ≠ 0 → y ≠ 0 → x ≠ y → z ≠ 0 → z ≠ x → z ≠ y → z = x+y := by decide
  apply apart g k
  have ky : act ρ k y ≠ x := by simpa [act_apply] using (apart 1 k).symm
  rw [aux _ _ _ hx hy xy (by simpa) hg (n g), aux _ _ _ hx hy xy (by simpa) ky hk]

lemma change (g : GQ) (hg : g c.sign ≠ c.sign) :
    ρ g ≠ 1 ∧ ∃ x : V, x ≠ 0 ∧ act ρ g x = x := by
  simp only [sign, map_mul, map_ofNat, map_sub, c.gal g hu, c.gal g hv, c.gal g hw] at hg
  constructor
  · intro e
    simp [act_apply,e] at hg
  by_contra! n
  have aux : ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ u → y ≠ v → x+y ≠ w →
      (x = v ∧ y = w) ∨ (x = w ∧ y = u) := by
    have list : ∀ x : V, x ≠ 0 → x = u ∨ x = v ∨ x = w := by decide
    intro x y hx hy
    rcases list x hx with rfl|rfl|rfl <;>
      rcases list y hy with rfl|rfl|rfl <;> decide
  have a := aux _ _ (by simpa using hu) (by simpa using hv)
    ((act ρ g).injective.ne (by decide)) (n _ hu) (n _ hv)
  rw [← map_add, ← w] at a
  apply hg
  have aw : act ρ g w = act ρ g u + act ρ g v := map_add _ _ _
  rcases a (n _ hw) with ⟨e,f⟩ | ⟨e,f⟩
  · rw [aw,e,f, show v+w=u by decide]
    ring
  · rw [aw,e,f, show w+u=v by decide]
    ring

lemma conjugate (h : SThree a b) (g : GQ) (hg : g c.sign ≠ c.sign) {y : V} (hy : y ≠ 0) :
    ∃ k : GQ, ρ (k*g*k⁻¹) ≠ 1 ∧ act ρ (k*g*k⁻¹) y = y := by
  obtain ⟨ne,x,hx,e⟩ := c.change g hg
  obtain ⟨k,rfl⟩ := c.trans h hx hy
  refine ⟨k,?_,?_⟩
  · simpa [mul_inv_eq_one] using ne
  rw [← act_mul, inv_mul_cancel_right, act_mul, e]

omit c in
lemma shapes (M : GR.Mat (ZMod p₂)) (hd : M.det ≠ 0) (hn : M ≠ 1) :
    (M *ᵥ u = u → M = !![1,1;0,1]) ∧ (M *ᵥ v = v → M = !![1,0;1,1]) := by
  rw [det_fin_two] at hd
  revert M
  decide


lemma abs_kernel {C : Type*} [CommGroup C] (χ : GQ →* C) (h : SThree a b)
    (g : GQ) (hg : g c.sign ≠ c.sign) (hx : χ g = 1) :
    GR.AbsIrr (ρ.comp χ.ker.subtype) := by
  let S := Off.space ρ χ
  have one : 1 ∈ S := by simpa using Off.action_mem (ρ := ρ) (map_one χ)
  have upper : (!![0,1;0,0]) ∈ S := by
    obtain ⟨k,ne,e⟩ := c.conjugate h g hg hu
    have m := Off.action_mem (ρ := ρ) (show χ (k*g*k⁻¹) = 1 by simp [hx])
    rw [(shapes _ (ρ.det _).ne_zero (fun he => ne (Units.ext he))).1 e] at m
    convert sub_mem m one using 1
    decide
  have lower : (!![0,0;1,0]) ∈ S := by
    obtain ⟨k,ne,e⟩ := c.conjugate h g hg hv
    have m := Off.action_mem (ρ := ρ) (show χ (k*g*k⁻¹) = 1 by simp [hx])
    rw [(shapes _ (ρ.det _).ne_zero (fun he => ne (Units.ext he))).2 e] at m
    convert sub_mem m one using 1
    decide
  change S = ⊤
  refine top_unique (fun X _ => ?_)
  convert add_mem (add_mem (S.smul_mem (X 0 1) upper) (S.smul_mem (X 1 0) lower))
    (add_mem (S.smul_mem (X 0 0) (Off.prod_mem upper lower))
      (S.smul_mem (X 1 1) (Off.prod_mem lower upper))) using 1
  simp [← Matrix.ext_iff]

lemma absolute (h : SThree a b) : ρ.AbsIrr :=
  (c.abs_kernel (1 : GQ →* (ZMod p₂)ˣ) h conjQ
    (Signs.conjugate_nonreal c.sign_sq h.negative) rfl).of_comp

lemma sound (h : Firm a b) : Sound ρ := by
  refine ⟨?_, (c.change _ (Signs.conjugate_nonreal c.sign_sq h.negative)).1⟩
  obtain ⟨g,hg,e⟩ : ∃ g : GQ, cycQ p₂ g = 1 ∧ g c.sign ≠ c.sign := by
    by_contra! hf
    have r : Signs.Root p₂ (dis a b) c.sign := ⟨c.sign_sq,hf⟩
    exact (r.negative h.negative).elim h.minus h.twice
  exact c.abs_kernel _ h.toSThree g e hg

end Cubic

end Swap
end OAI.NumberTheory.Transcendence.Modularity.Switch
