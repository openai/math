module
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Smooth group API

* A smooth group is a topological group.
* Smoothness rules for group operations.
* Operations on smooth homomorphisms (`SmoothGroupHom`).
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

variable {G H K : Type*}
  [Group G] [TopologicalSpace G] [Space G]
  [Group H] [TopologicalSpace H] [Space H]
  [Group K] [TopologicalSpace K] [Space K]

variable {X : Type*} [TopologicalSpace X] [Space X] {n : ℕ∞} {s : Set X} {x : X}

/-! ## Smooth groups -/

section
variable [SmoothGroup G] {f g : X → G}

instance (priority := 50) : IsTopologicalGroup G where
  continuous_mul := SmoothGroup.smooth_mul.continuous
  continuous_inv := SmoothGroup.smooth_inv.continuous

@[jet]
theorem SmoothWithin.gmul (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun x ↦ f x * g x) s x :=
  (SmoothGroup.smooth_mul.of_le le_top).smoothAt.comp_smoothWithin (hf.prodMk hg)

@[jet]
theorem SmoothWithin.ginv (hf : SmoothWithin n f s x) : SmoothWithin n (fun x ↦ (f x)⁻¹) s x :=
  (SmoothGroup.smooth_inv.of_le le_top).smoothAt.comp_smoothWithin hf

@[jet]
theorem SmoothWithin.gdiv (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun x ↦ f x / g x) s x := by
  simp only [div_eq_mul_inv]
  exact hf.gmul hg.ginv

@[jet]
theorem SmoothWithin.gpow (hf : SmoothWithin n f s x) (k : ℕ) : SmoothWithin n
    (fun x ↦ f x ^ k) s x := by
  induction k with
  | zero => simp only [pow_zero]; exact smooth_const.smoothWithin
  | succ k ih => simp only [pow_succ]; exact ih.gmul hf

@[jet]
theorem SmoothWithin.gzpow (hf : SmoothWithin n f s x) (k : ℤ) : SmoothWithin n
    (fun x ↦ f x ^ k) s x := by
  cases k with
  | ofNat k => simpa using hf.gpow k
  | negSucc k => simpa [zpow_negSucc] using (hf.gpow (k+1)).ginv

theorem SmoothAt.gmul (hf : SmoothAt n f x) (hg : SmoothAt n g x) : SmoothAt n
    (fun x ↦ f x * g x) x :=
  SmoothWithin.gmul hf hg

theorem SmoothAt.ginv (hf : SmoothAt n f x) : SmoothAt n (fun x ↦ (f x)⁻¹) x :=
  SmoothWithin.ginv hf

theorem SmoothAt.gdiv (hf : SmoothAt n f x) (hg : SmoothAt n g x) : SmoothAt n
    (fun x ↦ f x / g x) x :=
  SmoothWithin.gdiv hf hg

theorem SmoothAt.gpow (hf : SmoothAt n f x) (k : ℕ) : SmoothAt n (fun x ↦ f x ^ k) x :=
  SmoothWithin.gpow hf k

theorem SmoothAt.gzpow (hf : SmoothAt n f x) (k : ℤ) : SmoothAt n (fun x ↦ f x ^ k) x :=
  SmoothWithin.gzpow hf k

theorem SmoothOn.gmul (hf : SmoothOn n f s) (hg : SmoothOn n g s) : SmoothOn n
    (fun x ↦ f x * g x) s :=
  fun y hy ↦ SmoothWithin.gmul (hf y hy) (hg y hy)

theorem SmoothOn.ginv (hf : SmoothOn n f s) : SmoothOn n (fun x ↦ (f x)⁻¹) s :=
  fun y hy ↦ SmoothWithin.ginv (hf y hy)

theorem SmoothOn.gdiv (hf : SmoothOn n f s) (hg : SmoothOn n g s) : SmoothOn n
    (fun x ↦ f x / g x) s :=
  fun y hy ↦ SmoothWithin.gdiv (hf y hy) (hg y hy)

theorem SmoothOn.gpow (hf : SmoothOn n f s) (k : ℕ) : SmoothOn n (fun x ↦ f x ^ k) s :=
  fun y hy ↦ SmoothWithin.gpow (hf y hy) k

theorem SmoothOn.gzpow (hf : SmoothOn n f s) (k : ℤ) : SmoothOn n (fun x ↦ f x ^ k) s :=
  fun y hy ↦ SmoothWithin.gzpow (hf y hy) k

theorem Smooth.gmul (hf : Smooth n f) (hg : Smooth n g) : Smooth n (fun x ↦ f x * g x) :=
  fun y ↦ SmoothWithin.gmul (hf y) (hg y)

theorem Smooth.ginv (hf : Smooth n f) : Smooth n (fun x ↦ (f x)⁻¹) :=
  fun y ↦ SmoothWithin.ginv (hf y)

theorem Smooth.gdiv (hf : Smooth n f) (hg : Smooth n g) : Smooth n (fun x ↦ f x / g x) :=
  fun y ↦ SmoothWithin.gdiv (hf y) (hg y)

theorem Smooth.gpow (hf : Smooth n f) (k : ℕ) : Smooth n (fun x ↦ f x ^ k) :=
  fun y ↦ SmoothWithin.gpow (hf y) k

theorem Smooth.gzpow (hf : Smooth n f) (k : ℤ) : Smooth n (fun x ↦ f x ^ k) :=
  fun y ↦ SmoothWithin.gzpow (hf y) k

instance [SmoothGroup H] : SmoothGroup (G × H) where
  smooth_mul :=
    ((smooth_fst.comp smooth_fst).gmul (smooth_fst.comp smooth_snd)).prodMk
      ((smooth_snd.comp smooth_fst).gmul (smooth_snd.comp smooth_snd))
  smooth_inv := smooth_fst.ginv.prodMk smooth_snd.ginv

end

/-! ## Homomorphisms -/

namespace SmoothGroupHom

@[jet]
theorem smoothWithin_comp (p : G →G H) {f : X → G} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun x ↦ p (f x)) s x :=
  (p.smooth.of_le le_top).smoothAt.comp_smoothWithin hf

theorem continuous (p : G →G H) : Continuous p := p.smooth.continuous

instance : ContinuousMapClass (G →G H) G H where
  map_continuous := continuous

variable (G) in
/-- Identity. -/
def id : G →G G := ⟨.id _, smooth_id⟩

@[simp] theorem id_apply (g : G) : id G g = g := rfl

/-- Composition. -/
def comp (p : H →G K) (q : G →G H) : G →G K :=
  ⟨p.toMonoidHom.comp q.toMonoidHom, p.smooth.comp q.smooth⟩

@[simp] theorem comp_apply (p : H →G K) (q : G →G H) (g : G) :
    p.comp q g = p (q g) := rfl

@[simp] theorem id_comp (q : G →G H) : (id H).comp q = q := rfl

@[simp] theorem comp_id (q : G →G H) : q.comp (id G) = q := rfl

variable {L : Type*} [Group L] [TopologicalSpace L] [Space L]

theorem comp_assoc (p : K →G L) (q : H →G K) (r : G →G H) :
    (p.comp q).comp r = p.comp (q.comp r) := rfl

instance : One (G →G H) := ⟨⟨1, smooth_const⟩⟩

@[simp] theorem one_apply (g : G) : (1 : G →G H) g = 1 := rfl

@[simp] theorem one_comp (q : G →G H) : (1 : H →G K).comp q = 1 := rfl

@[simp] theorem comp_one (p : H →G K) : p.comp (1 : G →G H) = 1 := by ext; simp

variable (G H) in
/-- First projection. -/
def fst : G × H →G G := ⟨.fst .., smooth_fst⟩

variable (G H) in
/-- Second projection. -/
def snd : G × H →G H := ⟨.snd .., smooth_snd⟩

@[simp] theorem fst_apply (x : G × H) : fst G H x = x.1 := rfl

@[simp] theorem snd_apply (x : G × H) : snd G H x = x.2 := rfl

/-- Pairing. -/
def prod (p : G →G H) (q : G →G K) : G →G H × K :=
  ⟨p.toMonoidHom.prod q.toMonoidHom, p.smooth.prodMk q.smooth⟩

@[simp] theorem prod_apply (p : G →G H) (q : G →G K) (g : G) :
    p.prod q g = (p g, q g) := rfl

/-- Cartesian product. -/
def prodMap (p : G →G K) (q : H →G L) : G × H →G K × L :=
  (p.comp (fst G H)).prod (q.comp (snd G H))

@[simp] theorem prodMap_apply (p : G →G K) (q : H →G L) (x : G × H) :
    p.prodMap q x = (p x.1, q x.2) := rfl

variable (G H) in
/-- First inclusion. -/
def inl : G →G G × H := (id G).prod 1

variable (G H) in
/-- Second inclusion. -/
def inr : H →G G × H := prod 1 (id H)

@[simp] theorem inl_apply (g : G) : inl G H g = (g, 1) := rfl

@[simp] theorem inr_apply (h : H) : inr G H h = (1, h) := rfl

section Conj
variable [SmoothGroup G]

/-- Conjugation. -/
def conj (g : G) : G →G G :=
  ⟨(MulAut.conj g).toMonoidHom, (smooth_const.gmul smooth_id).gmul smooth_const⟩

@[simp] theorem conj_apply (g h : G) : conj g h = g * h * g⁻¹ := rfl

@[simp] theorem conj_one : conj 1 = id G := by ext; simp

theorem conj_mul (g h : G) : conj (g * h) = (conj g).comp (conj h) := by ext; simp [mul_assoc]

end Conj

/-! ### Commutative target -/

variable [SmoothGroup H] [IsMulCommutative H]
open scoped IsMulCommutative

instance : Mul (G →G H) := ⟨fun p q ↦ ⟨p.toMonoidHom * q.toMonoidHom, p.smooth.gmul q.smooth⟩⟩
instance : Inv (G →G H) := ⟨fun p ↦ ⟨p.toMonoidHom⁻¹, p.smooth.ginv⟩⟩
instance : Div (G →G H) := ⟨fun p q ↦ ⟨p.toMonoidHom / q.toMonoidHom, p.smooth.gdiv q.smooth⟩⟩
instance : Pow (G →G H) ℕ := ⟨fun p k ↦ ⟨p.toMonoidHom ^ k, p.smooth.gpow k⟩⟩
instance : Pow (G →G H) ℤ := ⟨fun p k ↦ ⟨p.toMonoidHom ^ k, p.smooth.gzpow k⟩⟩

instance : CommGroup (G →G H) :=
  toMonoidHom_injective.commGroup toMonoidHom rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem mul_apply (p q : G →G H) (g : G) : (p * q) g = p g * q g := rfl
@[simp] theorem inv_apply (p : G →G H) (g : G) : p⁻¹ g = (p g)⁻¹ := rfl
@[simp] theorem div_apply (p q : G →G H) (g : G) : (p / q) g = p g / q g := rfl
@[simp] theorem pow_apply (p : G →G H) (k : ℕ) (g : G) : (p ^ k) g = p g ^ k := rfl
@[simp] theorem zpow_apply (p : G →G H) (k : ℤ) (g : G) : (p ^ k) g = p g ^ k := rfl

end SmoothGroupHom
end Yamabe.Manifolds

end

end

end OAI
