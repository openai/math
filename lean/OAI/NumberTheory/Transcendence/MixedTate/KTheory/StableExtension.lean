module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableStatement
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Components

/-!
# Additive invariants of core homology from doubling systems

We analyze additive quotients of the positive-degree homology of a core,
given a doubling system of objects cofinal up to retracts (`AutData`).
We give an extension procedure for block-additive families of invariants on
the homology of these automorphism groups to additive invariants on core homology.
As a result, `StableIso` reduces to block-additivity of the telescope maps.

The key is stabilization along arbitrary retracts: a retract of objects gives
an inclusion of automorphism groups by extending trivially on the "complement"
(which needn't be representable). For two orthogonal retracts between the same objects,
one can construct an automorphism exchanging them. Thus the two inclusions are
conjugate, so agree on homology. This ensures independence of choices in
the extension procedure.

We also reduce `UnitsQiso` to the same block-additivity result, by considering
the sum of evaluations on tori.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
open Cx

/-- Rational homology of a group in degree `-i`. -/
abbrev GH (G : Type) [Group G] (i : ℤ) := (Chains G).H i

variable {G J K : Type} [Group G] [Group J] [Group K] {i : ℤ}

namespace GH

def push (f : G →* J) : GH G i →+ GH J i := (chainsMap f).H i

@[simp] lemma push_id (x : GH G i) : push (.id G) x = x := by
  rw [push, chainsMap_id, id_H, AddMonoidHom.id_apply]

lemma push_push (g : J →* K) (f : G →* J) (x : GH G i) :
    push g (push f x) = push (g.comp f) x := by
  rw [push, push, push, chainsMap_comp, comp_H, AddMonoidHom.comp_apply]

lemma push_comp_eq (x : GH G i) {g : J →* K} {f : G →* J} {h : G →* K}
    (eq : ∀ a, g (f a) = h a) :
    push g (push f x) = push h x := by
  rw [push_push, show g.comp f = h from MonoidHom.ext eq]

lemma push_left_inverse (x : GH G i) {f : G →* J} {g : J →* G}
    (h : ∀ a, g (f a) = a) : push g (push f x) = x :=
  (push_comp_eq x h).trans (push_id x)

lemma push_trivial (hi : i < 0) (x : GH G i) :
    push (1 : G →* J) x = 0 := by
  change (SC.chainMap ℚ (nerveMap ((Functor.const (SingleObj G)).obj (SingleObj.star J)))).H i x = 0
  rw [SC.nerveMap_const]
  let y : (nerve (SingleObj J)).obj (.op ⟨0⟩) := ComposableArrows.mk₀ (SingleObj.star J)
  have h := (SC.constHomotopy ℚ (nerve (SingleObj G)) y).H_eq i
  change (SC.chainMap ℚ (SSet.const y)).H i x = 0
  refine (DFunLike.congr_fun h x).trans ?_
  rw [Hom.comp_H, AddMonoidHom.comp_apply]
  have : Subsingleton ((single 0 ℚ).E i) := single.isGE _ hi
  rw [Subsingleton.elim ((SC.aug ..).H i x) 0, map_zero]

lemma push_eq_of_conjugate (f g : G →* J) (a : J) (h : ∀ v, a * f v = g v * a) :
    push (i := i) f = push g :=
  SC.barMap_H_nat (SingleObj.natTrans a h) i

lemma subsingleton (hi : 0 < i) : Subsingleton (GH G i) := by
  have := chains_isLE G i hi
  infer_instance

end GH

open GH

variable {V : Type} [AddCommGroup V]

/-- Additivity condition for a family of maps from a block system. -/
def Blocks.BlockAdditive (B : Blocks.{0}) (p : ∀ r, GH (B.G r) i →+ V) : Prop :=
  ∀ (r : ℕ) ⦃G : Type⦄ [Group G] (f g : G →* B.G r) (x : GH G i),
    p (r+1) (push ((B.block r).comp (f.prod g)) x) = p r (push f x) + p r (push g x)

/-! ### Stabilization on automorphism groups -/

namespace Stabilize

variable {C : Type} [SmallCategory C] [Preadditive C]
  {X Y Z X' Y' Z' : C}

/-- Stabilize an endomorphism along a retract. -/
def endo (e : Retract X Y) (f : X ⟶ X) : Y ⟶ Y :=
  𝟙 Y + e.r ≫ (f - 𝟙 X) ≫ e.i

lemma i_endo (e : Retract X Y) (f : X ⟶ X) :
    e.i ≫ endo e f = f ≫ e.i := by simp [endo]

lemma endo_id (e : Retract X Y) :
    endo e (𝟙 X) = 𝟙 Y := by simp [endo]

lemma endo_comp (e : Retract X Y) (f g : X ⟶ X) :
    endo e (f ≫ g) = endo e f ≫ endo e g := by
  rw [endo, endo, Preadditive.add_comp, Category.id_comp, Category.assoc, Category.assoc,
    i_endo, endo]
  simp only [Preadditive.sub_comp, Category.assoc, Category.id_comp, Preadditive.comp_sub]
  abel

/-- Stabilization on automorphisms. -/
def st (e : Retract X Y) : Aut X →* Aut Y where
  toFun f :=
    let g : X ≅ X := f
    { hom := endo e g.hom
      inv := endo e g.inv
      hom_inv_id := by rw [← endo_comp, g.hom_inv_id, endo_id]
      inv_hom_id := by rw [← endo_comp, g.inv_hom_id, endo_id] }
  map_one' := Iso.ext (endo_id e)
  map_mul' f g := Iso.ext (endo_comp e g.hom f.hom)

lemma st_hom (e : Retract X Y) (f : Aut X) :
    (st e f).hom = endo e f.hom := rfl

lemma st_injective (e : Retract X Y) : Function.Injective (st e) := by
  intro f g h
  have h' := congrArg (fun a : Aut Y ↦ e.i ≫ a.hom) h
  simp only [st_hom, i_endo] at h'
  exact Iso.ext ((cancel_mono _).mp h')

lemma st_refl : st (.refl X) = .id _ := by
  ext f
  simp [st_hom, endo]

lemma st_trans (e : Retract X Y) (d : Retract Y Z) :
    st (e.trans d) = (st d).comp (st e) := by
  ext f
  rw [MonoidHom.comp_apply, st_hom, st_hom, st_hom, endo, endo, endo, add_sub_cancel_left]
  simp

lemma st_iso (e : X ≅ Y) :
    st (.ofIso e) = e.conjAut.toMonoidHom := by
  ext f
  simp [st_hom, endo, Retract.ofIso, Iso.conjAut_apply, Iso.trans_hom]
  exact (Iso.trans_hom (show X ≅ X from f) e).symm

section Swap

variable (e d : Retract X Y) (h : e.i ≫ d.r = 0) (h' : d.i ≫ e.r = 0)

def swap : Y ⟶ Y :=
  𝟙 Y - (e.r - d.r) ≫ (e.i - d.i)

include h in
lemma i_swap : e.i ≫ swap e d = d.i := by
  rw [swap, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
    Preadditive.comp_sub _ e.r, h]
  simp

include h' in
lemma i'_swap : d.i ≫ swap e d = e.i := by
  rw [swap, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
    Preadditive.comp_sub _ e.r, h']
  simp

include h in
lemma swap_r : swap e d ≫ d.r = e.r := by
  rw [swap, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    Preadditive.sub_comp e.i, h]
  simp

include h h'

lemma swap_swap : swap e d ≫ swap e d = 𝟙 Y := by
  conv_lhs => lhs; unfold swap
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Preadditive.sub_comp e.i,
    i_swap _ _ h, i'_swap _ _ h', swap, ← neg_sub e.i, Preadditive.comp_neg,
    sub_neg_eq_add, sub_add_cancel]

/-- Orthogonal retracts give the same stabilization map on homology. -/
lemma push_st_eq :
    push (i := i) (st e) = push (st d) := by
  let s : Aut Y := ⟨swap e d, swap e d, swap_swap _ _ h h', swap_swap _ _ h h'⟩
  apply push_eq_of_conjugate _ _ s
  intro f
  apply Iso.ext
  change endo e f.hom ≫ swap e d = swap e d ≫ endo d f.hom
  rw [endo, endo, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
    Category.assoc, Category.assoc, i_swap _ _ h, ← Category.assoc (swap e d), swap_r _ _ h]

end Swap

section Sum
variable (b : BiprodData X Y Z) (c : BiprodData X' Y' Z')

def L : Retract X Z := ⟨b.inl, b.fst, b.inl_fst⟩
def R : Retract Y Z := ⟨b.inr, b.snd, b.inr_snd⟩

lemma push_halves {T : C} (e : Retract T X) (d : Retract T Y) :
    push (i := i) (st (e.trans (L b))) = push (st (d.trans (R b))) :=
  push_st_eq _ _ (by simp [L, R]) (by simp [L, R])

def combine (e : Retract X X') (d : Retract Y Y') : Retract Z Z' :=
  ⟨b.map c e.i d.i, c.map b e.r d.r, by simp [BiprodData.map_comp]⟩

/-- Form the block sum of two actions. -/
def actSum (f : G →* Aut X) (g : G →* Aut Y) : G →* Aut Z where
  toFun a := b.mapIso b (f a) (g a)
  map_one' := by rw [map_one, map_one]; exact Iso.ext b.map_id
  map_mul' a a' := by rw [map_mul, map_mul]; exact Iso.ext (BiprodData.map_comp ..).symm

lemma actSum_hom (f : G →* Aut X) (g : G →* Aut Y) (a : G) :
    (actSum b f g a).hom = b.map b (f a).hom (g a).hom := rfl

lemma actSum_left :
    actSum b (.id _) 1 = st (L b) := by
  ext a
  change b.map b a.hom (𝟙 Y) = 𝟙 _ + b.fst ≫ (a.hom - 𝟙 X) ≫ b.inl
  apply b.ext_to <;> simp

lemma actSum_right :
    actSum b 1 (.id _) = st (R b) := by
  ext a
  change b.map b (𝟙 X) a.hom = 𝟙 _ + b.snd ≫ (a.hom - 𝟙 Y) ≫ b.inr
  apply b.ext_to <;> simp

lemma st_combine (e : Retract X X') (d : Retract Y Y') (f : G →* Aut X) (g : G →* Aut Y) :
    (st (combine b c e d)).comp (actSum b f g) =
      actSum c ((st e).comp f) ((st d).comp g) := by
  ext a
  apply c.ext_to <;> simp [st_hom, actSum_hom, endo, combine]

/-- Local additivity condition on classes from automorphism groups. -/
def SumRel (p : GH (Aut X) i →+ V) (q : GH (Aut Y) i →+ V) (t : GH (Aut Z) i →+ V) : Prop :=
  ∀ ⦃G : Type⦄ [Group G] (f : G →* Aut X) (g : G →* Aut Y) (z : GH G i),
    t (push (actSum b f g) z) = p (push f z) + q (push g z)

variable {b} {p : GH (Aut X) i →+ V} {q : GH (Aut Y) i →+ V} {t : GH (Aut Z) i →+ V}

lemma SumRel.left (h : SumRel b p q t) (hi : i < 0) (x : GH (Aut X) i) :
    t (push (st (L b)) x) = p x := by
  rw [← actSum_left, h, push_id, push_trivial hi, map_zero, add_zero]

lemma SumRel.right (h : SumRel b p q t) (hi : i < 0) (y : GH (Aut Y) i) :
    t (push (st (R b)) y) = q y := by
  rw [← actSum_right, h, push_id, push_trivial hi, map_zero, zero_add]

lemma SumRel.push_st (h : SumRel b p q t) (hi : i < 0) {T : C}
    (e : Retract T X) (d : Retract T Y) (x : GH (Aut T) i) :
    p (push (st e) x) = q (push (st d) x) := by
  rw [← h.left hi, ← h.right hi, push_push, push_push, ← st_trans, ← st_trans, push_halves b e d]

end Sum

/-! ### Criterion for additivity -/

/-- Restrict to automorphism groups. -/
def restrict (u : (SC.bar (Core C)).H i →+ V) (X : C) : GH (Aut X) i →+ V :=
  u.comp (SC.autClass X i)

def functor (f : G →* Aut X) : SingleObj G ⥤ C where
  obj _ := X
  map a := (f a).hom
  map_id _ := by rw [SingleObj.id_as_one, map_one]; rfl
  map_comp _ _ := by rw [SingleObj.comp_as_mul, map_mul]; rfl

omit [Preadditive C] in
lemma autClass_push (f : G →* Aut X) (z : GH G i) :
    SC.autClass X i (push f z) =
      (SC.barMap (Core.functorToCore (functor f))).H i z := by
  have h : Core.functorToCore (functor f) = f.toFunctor ⋙ SC.autIncl X := by
    change Core.functorToCore ((f.toFunctor ⋙ SC.autIncl X) ⋙ Core.inclusion C) = _
    rw [Core.functorToCore_comp_left, Core.functorToCore_inclusion, Functor.comp_id]
  rw [h, SC.barMap_comp, Hom.comp_H]
  rfl

omit [Preadditive C] in
lemma restrict_push (u : (SC.bar (Core C)).H i →+ V) (f : G →* Aut X) (z : GH G i) :
    restrict u X (push f z) =
      u ((SC.barMap (Core.functorToCore (functor f))).H i z) := by
  rw [restrict, AddMonoidHom.comp_apply, autClass_push]

lemma isAdditive_iff (u : (SC.bar (Core C)).H i →+ V) :
    IsAdditive u ↔
    ∀ {X Y Z : C} (b : BiprodData X Y Z), SumRel b (restrict u X) (restrict u Y) (restrict u Z) := by
  constructor
  · intro hu X Y Z b G _ f g z
    rw [restrict_push, restrict_push, restrict_push]
    exact hu (pointwiseSumData (functor f) (functor g) (fun _ ↦ b)) z
  intro h D _ F F' H b z
  let w := (SC.barMap (Core.functorToCore (𝟭 D))).H i z
  have eq (L : D ⥤ C) : (SC.barMap (Core.functorToCore L)).H i z = (SC.barMap L.core).H i w := by
    rw [← Functor.id_comp L, Core.functorToCore_comp_right, SC.barMap_comp, Hom.comp_H]
    rfl
  rw [eq, eq, eq]
  induction w using SC.core_induction with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]; abel
  | autClass x z =>
    rw [SC.autClass_map, SC.autClass_map, SC.autClass_map]
    have : actSum (b.app x) (F.mapAut x) (F'.mapAut x) = H.mapAut x := by
      ext a
      exact b.app_map a.hom
    rw [← this]
    exact h (b.app x) _ _ z

lemma restrict_push_st [HasBinaryBiproducts C] {u : (SC.bar (Core C)).H i →+ V}
    (hu : IsAdditive u) (hi : i < 0) (e : Retract X Y) (x : GH (Aut X) i) :
    restrict u Y (push (st e) x) = restrict u X x := by
  rw [((isAdditive_iff _).mp hu (BiprodData.std Y X)).push_st hi e (.refl _), st_refl, push_id]

end Stabilize

/-! ### Extension from stages -/

namespace AutData
open Stabilize

variable {B : Blocks.{0}} {C : Type} [SmallCategory C] [Preadditive C] (A : AutData B C)
  {r s : ℕ}

lemma autClass_push_iso (z : GH (B.G r) i) :
    SC.autClass (A.X r) i (push (A.iso r).toMonoidHom z) =
      (SC.barMap (Core.functorToCore (A.act r))).H i z :=
  autClass_push (A.iso r).toMonoidHom z

section

variable (q : ∀ r, GH (Aut (A.X r)) i →+ V)

variable (hi : i < 0) (hq : ∀ r, SumRel (A.b r) (q r) (q r) (q (r+1))) {Y : C}
include hi hq

lemma pad (h : r ≤ s) (e : Retract Y (A.X r)) :
    ∃ d : Retract Y (A.X s), ∀ x, q s (push (st d) x) = q r (push (st e) x) := by
  induction s, h using Nat.le_induction with
  | base => exact ⟨e, fun _ ↦ rfl⟩
  | succ s _ ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d.trans (L (A.b s)), fun _ ↦ ?_⟩
    rw [st_trans, ← push_push, (hq s).left hi, hd]

lemma independent (e : Retract Y (A.X r)) (d : Retract Y (A.X s)) (x : GH (Aut Y) i) :
    q r (push (st e) x) = q s (push (st d) x) := by
  obtain ⟨e', he'⟩ := A.pad q hi hq (le_max_left r s) e
  obtain ⟨d', hd'⟩ := A.pad q hi hq (le_max_right r s) d
  rw [← he', ← hd']
  exact (hq _).push_st hi e' d' x

lemma extend_obj (Y : C) : ∃ t : GH (Aut Y) i →+ V,
    ∀ {r} (e : Retract Y (A.X r)) x, t x = q r (push (st e) x) := by
  obtain ⟨r, ⟨e⟩⟩ := A.cofinal Y
  exact ⟨(q r).comp (push (st e)), fun d x ↦ A.independent q hi hq e d x⟩

lemma extend_stages :
    ∃ u : (SC.bar (Core C)).H i →+ V, IsAdditive u ∧ ∀ r, restrict u (A.X r) = q r := by
  choose t ht using A.extend_obj q hi hq
  have conj {X Y : C} (a : X ≅ Y) (x : GH (Aut X) i) :
      t Y (push a.conjAut.toMonoidHom x) = t X x := by
    obtain ⟨r, ⟨e⟩⟩ := A.cofinal Y
    rw [ht Y e, push_push, ← st_iso, ← st_trans, ← ht X]
  let u := SC.coreDesc t conj
  have res (Y : C) : restrict u Y = t Y := by
    ext x
    exact SC.coreDesc_autClass t conj x
  refine ⟨u, (isAdditive_iff u).mpr ?_, ?_⟩
  · intro X Y Z b
    rw [res, res, res]
    obtain ⟨r, ⟨e⟩⟩ := A.cofinal X
    obtain ⟨s, ⟨d⟩⟩ := A.cofinal Y
    obtain ⟨e', _⟩ := A.pad q hi hq (le_max_left r s) e
    obtain ⟨d', _⟩ := A.pad q hi hq (le_max_right r s) d
    intro G _ f g z
    rw [ht X e', ht Y d', ht Z (combine b (A.b _) e' d'), push_push, st_combine, hq,
      push_push, push_push]
  · intro r
    rw [res]
    ext x
    rw [ht _ (.refl (A.X r)), st_refl, push_id]

end

lemma extend (hi : i < 0) {p : ∀ r, GH (B.G r) i →+ V} (hp : B.BlockAdditive p) :
    ∃ u : (SC.bar (Core C)).H i →+ V, IsAdditive u ∧
      ∀ r z, u ((SC.barMap (Core.functorToCore (A.act r))).H i z) = p r z := by
  let j (r) := (A.iso r).symm.toMonoidHom
  let q (r) := (p r).comp (push (j r))
  have hq (r) : SumRel (A.b r) (q r) (q r) (q (r+1)) := by
    intro G _ f g z
    have : (j (r+1)).comp (actSum (A.b r) f g) =
        (B.block r).comp (((j r).comp f).prod ((j r).comp g)) := by
      refine MonoidHom.ext fun a ↦ (A.iso (r+1)).injective ?_
      change A.iso (r+1) ((A.iso _).symm _) =
        A.iso (r+1) (B.block r ((A.iso r).symm (f a), (A.iso r).symm (g a)))
      rw [MulEquiv.apply_symm_apply, A.iso_block, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply]
      rfl
    simp only [q, AddMonoidHom.comp_apply, push_push, this]
    exact hp _ _ _ _
  obtain ⟨u, hu, wr⟩ := A.extend_stages q hi hq
  refine ⟨u, hu, fun r z ↦ ?_⟩
  rw [← autClass_push_iso]
  change restrict u (A.X r) _ = _
  rw [wr]
  dsimp only [q, AddMonoidHom.comp_apply]
  rw [push_left_inverse]
  exact (A.iso r).symm_apply_apply

lemma induction [HasBinaryBiproducts C] (hi : i < 0)
    {u : (SC.bar (Core C)).H i →+ V} (hu : IsAdditive u) {P : V → Prop}
    (zero : P 0) (add : ∀ v w, P v → P w → P (v+w))
    (act : ∀ r z, P (u ((SC.barMap (Core.functorToCore (A.act r))).H i z)))
    (x : (SC.bar (Core C)).H i) : P (u x) := by
  induction x using SC.core_induction with
  | zero => rwa [map_zero]
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh
  | autClass Y z =>
    obtain ⟨r, ⟨e⟩⟩ := A.cofinal Y
    change P (restrict u Y z)
    rw [← restrict_push_st hu hi e]
    specialize act r (push (A.iso r).symm.toMonoidHom (push (st e) z))
    rw [← autClass_push_iso, push_left_inverse] at act
    · exact act
    exact (A.iso r).apply_symm_apply

end AutData

/-- Map to telescope homology. -/
abbrev Blocks.stage (B : Blocks.{0}) (i : ℤ) (r : ℕ) :
    GH (B.G r) i →+ B.Tel.H i :=
  (tel.ι B.step r).H i

/-- Block additivity of the stage maps in positive homological degrees. -/
def StageAdditivity : Prop :=
  ∀ (B : Blocks.{0}) {i : ℤ}, i < 0 → B.BlockAdditive (B.stage i)

theorem StableIso.assemblyStep (h : StageAdditivity) : StableIso := by
  intro B C _ _ _ A i hi V _ _ f hf m hm
  constructor
  · obtain ⟨u, hu, wu⟩ := A.extend hi (h B hi)
    obtain ⟨g, hg⟩ := hf.desc u hu
    apply Function.LeftInverse.injective (g := g)
    intro x
    obtain ⟨r, z, rfl⟩ := tel.H_surj B.step x
    rw [hm, hg, wu]
  · intro v
    obtain ⟨x, rfl⟩ := hf.surjective v
    change f x ∈ m.range
    exact A.induction hi hf.additive (P := (· ∈ m.range)) m.range.zero_mem
      (fun _ _ ↦ m.range.add_mem) (fun r z ↦ ⟨_, hm r z⟩) x

/-! ### The converse: descent to telescope homology -/

namespace Blocks

open Equiv
variable (B : Blocks.{0}) {r : ℕ}

/-- Averaging on group homology. -/
def av : GH (B.G r) i →+ GH (B.G r) i := (B.avg r).H i

lemma av_perm (σ : Perm (Rows r)) (x : GH (B.G r) i) :
    B.av (push (B.perm σ) x) = B.av x := by
  change (B.avg r).H i ((B.permMap σ).H i x) = (B.avg r).H i x
  rw [← AddMonoidHom.comp_apply, ← comp_H, perm_avg]

lemma post_av [Module ℚ V] (f : GH (B.G r) i →+ V) (x : GH (B.G r) i)
    (h : ∀ σ, f (push (B.perm σ) x) = f x) :
    f (B.av x) = f x := by
  change ∀ σ, f ((B.permMap σ).H i x) = _ at h
  rw [av, avg, Cx.smul_H, Cx.sum_H, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
    map_rat_smul, map_sum]
  simp only [h]
  exact normalized_sum_const _

lemma av_av (x : GH (B.G r) i) : B.av (B.av x) = B.av x :=
  B.post_av B.av x (fun σ => B.av_perm σ x)

def double : GH (B.G r) i →+ GH (B.G (r+1)) i :=
  B.av.comp (push (B.dbl r))
def stabilize : GH (B.G r) i →+ GH (B.G (r+1)) i :=
  B.av.comp (push (B.stab r))

lemma double_apply (x : GH (B.G r) i) : B.double x = B.av (push (B.dbl r) x) := rfl
lemma stabilize_apply (x : GH (B.G r) i) : B.stabilize x = B.av (push (B.stab r) x) := rfl

lemma double_eq : B.double = (B.D r).H i := by rw [D, comp_H]; rfl
lemma stabilize_eq : B.stabilize = (B.S r).H i := by rw [S, comp_H]; rfl

lemma double_av (x : GH (B.G r) i) : B.double (B.av x) = B.double x := by
  rw [double_eq, av, ← AddMonoidHom.comp_apply, ← comp_H, avg_D]
lemma stabilize_av (x : GH (B.G r) i) : B.stabilize (B.av x) = B.stabilize x := by
  rw [stabilize_eq, av, ← AddMonoidHom.comp_apply, ← comp_H, avg_S]

lemma step_H (hi : i < 0) (x : GH (B.G r) i) :
    (B.step r).H i x = ca r • B.double x + cb r • B.stabilize x := by
  have hz : (B.Z r).H i x = 0 := by
    rw [Z, comp_H]
    change (B.avg (r+1)).H i (push 1 x) = 0
    rw [push_trivial hi, map_zero]
  simp [step, hz, double_eq, stabilize_eq]

lemma stage_step (x : GH (B.G r) i) :
    B.stage i (r+1) ((B.step r).H i x) = B.stage i r x :=
  tel.ι_succ_H ..

lemma stage_av (x : GH (B.G r) i) : B.stage i r (B.av x) = B.stage i r x := by
  rw [← stage_step, av, ← AddMonoidHom.comp_apply ((B.step r).H i), ← comp_H, avg_step, stage_step]

lemma stage_perm (σ : Perm (Rows r)) (x : GH (B.G r) i) :
    B.stage i r (push (B.perm σ) x) = B.stage i r x := by
  rw [← stage_av, av_perm, stage_av]

lemma post_step [Module ℚ V] (hi : i < 0) (f : GH (B.G (r+1)) i →+ V)
    (x : GH (B.G r) i) (v : V) (hd : f (B.double x) = (2 : ℚ) • v)
    (hs : f (B.stabilize x) = v) :
    f ((B.step r).H i x) = v := by
  rw [step_H B hi, map_add, map_rat_smul, map_rat_smul, hd, hs,
    smul_smul, ← add_smul, ca_add_cb, one_smul]

variable {B} {p : ∀ r, GH (B.G r) i →+ V}

lemma BlockAdditive.dbl (hp : B.BlockAdditive p) (x : GH (B.G r) i) :
    p (r+1) (push (B.dbl r) x) = p r x + p r x := by
  rw [Blocks.dbl, hp, push_id]

lemma BlockAdditive.stab (hp : B.BlockAdditive p) (hi : i < 0) (x : GH (B.G r) i) :
    p (r+1) (push (B.stab r) x) = p r x := by
  have h := hp r (.id _) 1 x
  rw [push_id, push_trivial hi, map_zero, add_zero] at h
  exact h

lemma BlockAdditive.desc [Module ℚ V] (hp : B.BlockAdditive p) (hi : i < 0)
    (inv : ∀ r σ x, p r (push (B.perm σ) x) = p r x) :
    ∃ u : B.Tel.H i →+ V, ∀ r x, u (B.stage i r x) = p r x := by
  have av r x : p r (B.av x) = p r x :=
    B.post_av (p r) x (fun σ => inv _ σ x)
  have step r x : p (r+1) ((B.step r).H i x) = p r x := by
    apply B.post_step hi
    · rw [double_apply, av, hp.dbl, two_smul]
    · rw [stabilize_apply, av, hp.stab hi]
  exact ⟨tel.HDesc p step, fun _ x ↦ tel.HDesc_ι p step x⟩

end Blocks

/-! ### Application to tori -/

namespace Tor

variable (R : Type) [CommRing R] {r : ℕ}

def sumEval (i : ℤ) (r : ℕ) : GH ((torus R).G r) i →+ GH Rˣ i :=
  ∑ j : Rows r, push (eval R j)

lemma sumEval_post (f : G →* (torus R).G r) (z : GH G i) :
    sumEval R i r (push f z) = ∑ j : Rows r, push ((eval R j).comp f) z := by
  simp [sumEval, push_push]

lemma sumEval_perm (σ : Equiv.Perm (Rows r)) (x : GH ((torus R).G r) i) :
    sumEval R i r (push ((torus R).perm σ) x) = sumEval R i r x := by
  rw [sumEval_post, sumEval, AddMonoidHom.finsetSum_apply]
  exact Equiv.sum_comp σ.symm (fun j ↦ push (eval R j) x)

lemma sumEval_additive : (torus R).BlockAdditive (sumEval R i) := by
  intro r G _ f g z
  have hl (j : Rows r) :
      (eval R (left j)).comp (((torus R).block r).comp (f.prod g)) = (eval R j).comp f :=
    MonoidHom.ext fun _ ↦ block_left _ _
  have hr (j : Rows r) :
      (eval R (right j)).comp (((torus R).block r).comp (f.prod g)) = (eval R j).comp g :=
    MonoidHom.ext fun _ ↦ block_right _ _
  rw [sumEval_post, sum_halves, sumEval_post, sumEval_post]
  simp only [hl, hr]

lemma sumEval_injective : Function.Injective (sumEval R i 0) := by
  apply Function.LeftInverse.injective (g := push (scalar R (Rows 0)))
  intro x
  rw [sumEval, AddMonoidHom.finsetSum_apply, Fintype.sum_subsingleton _ 0, push_push, scalar_eval, push_id]

lemma stage_injective (hi : i < 0) : Function.Injective ((torus R).stage i 0) := by
  obtain ⟨u, hu⟩ := (sumEval_additive R).desc hi (fun _ ↦ sumEval_perm R)
  intro x y h
  exact sumEval_injective R (by rw [← hu, ← hu, h])

lemma stage_surjective (h : StageAdditivity) (hi : i < 0) :
    Function.Surjective ((torus R).stage i 0) := by
  intro x
  obtain ⟨r, z, rfl⟩ := tel.H_surj (torus R).step x
  change (torus R).stage i r z ∈ ((torus R).stage i 0).range
  induction r with
  | zero => exact ⟨z, rfl⟩
  | succ r ih =>
    have he := h (torus R) hi r
      ((MonoidHom.fst ..).comp (split R r)) ((MonoidHom.snd ..).comp (split R r)) z
    change (torus R).stage i (r+1) (push ((block R r).comp (split R r)) z) = _ at he
    rw [block_split, push_id] at he
    rw [he]
    exact add_mem (ih _) (ih _)

end Tor

theorem intoTelTor_zero_qiso (h : StageAdditivity) (R : CommRingCat.{0}) :
    ((intoTelTor 0).app R).Qiso := by
  intro i
  change Function.Bijective ((torus R).stage i 0)
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · exact ⟨Tor.stage_injective R hi, Tor.stage_surjective R h hi⟩
  · exact bijective_intoTelTor_zero 0 R
  · have := (torus R).tel_isLE i hi
    have := GH.subsingleton (G := (torus R).G 0) hi
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

theorem UnitsQiso.assemblyStep (h : StageAdditivity) : UnitsQiso := by
  intro R
  suffices (unitsToTor.app R).Qiso from (intoTelTor_zero_qiso h R).comp this
  let f := unitsToTor.app R
  apply SC.qiso_of_inverse f (inv f)
  · intro i
    change (f ≫ inv f).H i = _
    rw [IsIso.hom_inv_id, id_H]
  · intro i
    change (inv f ≫ f).H i = _
    rw [IsIso.inv_hom_id, id_H]

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
