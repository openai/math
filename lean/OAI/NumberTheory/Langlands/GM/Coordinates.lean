module

public import OAI.NumberTheory.Langlands.WD.Operators
public import OAI.NumberTheory.Langlands.LocalWD.Comparison.Frame.Specialize
public import OAI.NumberTheory.Langlands.GM.Tannaka
import OAI.NumberTheory.Langlands.GM.RationalPoints

/-!
# Normalized tensor coordinates
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LocalWD Comparison

open Module
open scoped TensorProduct Kronecker

variable {k Γ W S : Type} [Field k] [CharZero k] [Group Γ] [Group W]
  [TopologicalSpace W] [WeilDegree W] [CommRing S] [Algebra k S]
  {C : Comparison k Γ W S}

variable {n : Type} [Fintype n] [DecidableEq n]
  {G : Subgroup (Gl n k)} {p : Γ →* G}

/-- Module trivial on the connected component. -/
def Discrete (X : FRep k G) : Prop :=
  (idComp k G).subgroupOf G ≤ X.ρ.ker

variable (C p)

/-- A normalized tensor identification. `p` is the local representation
into G. We quantify over all algebraic modules and *all* frames of them,
to avoid bookkeeping of tensor coherence choices, using the canonical
map on frames via any intertwiner as the naturality constraint. On modules
factoring through the component group we require the constant identification. -/
structure Coordinates where
  iso {X : FRep k G} (hx : X.Algebraic) {D : WD k W}
    (F : C.Frame (X.comp p) D) : D ≃ₗ[k] X
  natural {X X' : FRep k G} (hx : X.Algebraic) (hx' : X'.Algebraic) {D D' : WD k W}
    (F : C.Frame (X.comp p) D) (F' : C.Frame (X'.comp p) D') (f : X.Hom X') (x : D) :
    iso hx' F' (F.map F' (f.restrict p) x) = f (iso hx F x)
  tensor {X X' : FRep k G} (hx : X.Algebraic) (hx' : X'.Algebraic) {D D' : WD k W}
    (F : C.Frame (X.comp p) D) (F' : C.Frame (X'.comp p) D') (x : D) (x' : D') :
    iso (hx.tensor hx') (F.tensor F') (x ⊗ₜ[k] x') =
      iso hx F x ⊗ₜ[k] iso hx' F' x'
  constant {X : FRep k G} (hx : X.Algebraic) (hd : Discrete X)
    {D : WD k W} (F : C.Frame (X.comp p) D) :
    F.Constant (iso hx F)

/-- Conditions on a local representation. -/
structure Works : Prop where
  closed : LAG.ZClosed k (G : Set (Gl n k))
  smooth {X : FRep k G} (hx : X.Algebraic) (hd : Discrete X) :
    Frame.Smooth C (X.comp p)
  admissible (Y : FRep k Γ) (hy : ((taut G).comp p).TensorGenerated Y) :
    ∃ D, Nonempty (C.Frame Y D)

variable {C p}

omit [CharZero k] in
theorem gen_comp {X : FRep k G} (hx : X.Algebraic) (p : Γ →* G) :
    ((taut G).comp p).TensorGenerated (X.comp p) :=
  (tensorGenerated_iff.mpr hx).comp p

namespace Works

variable (e : Works C p)
include e

theorem adm {X : FRep k G} (hx : X.Algebraic) : ∃ D, Nonempty (C.Frame (X.comp p) D) :=
  e.admissible _ (gen_comp hx p)

private theorem aux
    {R : Subalgebra k C.L}
    (h : ∀ Y, ((taut G).comp p).TensorGenerated Y →
      ∀ {D} (F : C.Frame Y D), F.Contained R)
    (s : ∀ {Y D} (F : C.Frame Y D), F.Contained R → (D ≃ₗ[k] Y))
    (nat : ∀ {Y Y' D D'} (F : C.Frame Y D) (F' : C.Frame Y' D') a b (f : Y.Hom Y') (x : D),
      s F' b (F.map F' f x) = f (s F a x))
    (ten : ∀ {Y Y' D D'} (F : C.Frame Y D) (F' : C.Frame Y' D')
      (a : F.Contained R) (b : F'.Contained R) (x : D) (x' : D'),
      s (F.tensor F') (a.tensor b) (x ⊗ₜ[k] x') = s F a x ⊗ₜ[k] s F' b x')
    (con : ∀ {Y D} (F : C.Frame Y D) a, Frame.Smooth C Y → F.Constant (s F a)) :
    Nonempty (Coordinates C p) := ⟨{
    iso := fun hx _ F => s F (h _ (gen_comp hx p) F)
    natural := fun hx hy _ _ F F' f =>
      nat F F' (h _ (gen_comp hx p) F) (h _ (gen_comp hy p) F') (f.restrict p)
    tensor := fun hx hy _ _ F F' =>
      ten F F' (h _ (gen_comp hx p) F) (h _ (gen_comp hy p) F')
    constant := fun hx hd _ F => con F _ (e.smooth hx hd) }⟩

theorem coordinates [IsAlgClosed k] : Nonempty (Coordinates C p) := by
  obtain ⟨R,_,h⟩ := Frame.exists_contained _ e.admissible
  obtain ⟨t⟩ : Nonempty (R →ₐ[k] k) := exists_specialization
  exact aux e h (fun _ a => Frame.spec a t)
    (fun _ _ a b => Frame.spec_natural a b t)
    (fun _ _ a b => Frame.spec_tensor a b t)
    (fun _ a => Frame.spec_constant a t)

end Works

namespace Coordinates

variable (c d : Coordinates C p)

/-- Action of the identity component. -/
def act (a : G) (ha : a.val ∈ idComp k G) : Coordinates C p where
  iso {X} hx _ F := (c.iso hx F).trans (.ofBijective (X.ρ a)
    ((End.isUnit_iff _).mp ((Group.isUnit a).map X.ρ)))
  natural {X Y} hx hy _ _ F F' f x := by
    change Y.ρ a (c.iso hy F' _) = _
    rw [c.natural]
    exact (f.isIntertwining _ _ _ _).symm
  tensor {X Y} hx hy _ _ F F' x y := by
    change (X.tensor Y).ρ a (c.iso _ _ _) = _
    rw [c.tensor,FRep.ρ_tensor,TensorProduct.map_tmul]
    rfl
  constant {X} hx hd _ F := by
    have h : X.ρ a = 1 := hd (show a ∈ _ from ha)
    convert c.constant hx hd F using 1
    refine LinearEquiv.ext fun x => ?_
    change X.ρ a _ = _
    rw [h]
    rfl

variable (e : Works C p) (i : W ⊕ k)
include e

private theorem op {X : FRep k G} (hx : X.Algebraic) :
    ∃ t : End k X, ∀ {D : WD k W} (F : C.Frame (X.comp p) D) (x : D),
      t (c.iso hx F x) = d.iso hx F (D.operator i x) := by
  obtain ⟨D,⟨F⟩⟩ := e.adm hx
  let t := (d.iso hx F).toLinearMap ∘ₗ (D.operator i) ∘ₗ (c.iso hx F).symm.toLinearMap
  refine ⟨t,fun {D'} F' x => ?_⟩
  let f := F'.map F (.id _)
  have h : c.iso hx F (f x) = _ := c.natural hx hx F' F (.id _) x
  change _ = c.iso hx F' x at h
  rw [← h]
  change d.iso hx F (D.operator i ((c.iso hx F).symm _)) = _
  rw [LinearEquiv.symm_apply_apply,← f.map_operator]
  exact d.natural hx hx F' F (.id _) _

omit e in
def component (C : Comparison k Γ W S) (p : Γ →* G) : W ⊕ k → G
  | .inl w => p (C.π w)
  | .inr _ => 1

variable [IsAlgClosed k]

theorem transition :
    ∃ a : G, a.val * (component C p i).val⁻¹ ∈ idComp k G ∧
    ∀ {X : FRep k G} (hx : X.Algebraic) {D} (F : C.Frame (X.comp p) D) (x : D),
      X.ρ a (c.iso hx F x) = d.iso hx F (D.operator i x) := by
  choose t ht using fun (X : FRep k G) hx => op c d e i (X := X) hx
  have hdis {X : FRep k G} (hx : X.Algebraic) (hd : Discrete X) :
      t X hx = X.ρ (component C p i) := by
    obtain ⟨D,⟨F⟩⟩ := e.adm hx
    have s := e.smooth hx hd
    have q := d.constant hx hd F
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := (c.iso hx F).surjective x
    rw [ht,(c.constant hx hd F).unique q]
    cases i with
    | inl w => exact q.weil s w x
    | inr _ =>
      rw [component,map_one,D.trivial_operator (F.N_zero s)]
      rfl
  have hop : IsTensorOp t := by
    constructor
    · intro X Y hx hy f x
      obtain ⟨D,⟨F⟩⟩ := e.adm hx
      obtain ⟨D',⟨F'⟩⟩ := e.adm hy
      obtain ⟨x,rfl⟩ := (c.iso hx F).surjective x
      rw [← c.natural hx hy F F',ht,ht,← WD.Hom.map_operator,d.natural]
    · intro X Y hx hy x y
      obtain ⟨D,⟨F⟩⟩ := e.adm hx
      obtain ⟨D',⟨F'⟩⟩ := e.adm hy
      obtain ⟨x,rfl⟩ := (c.iso hx F).surjective x
      obtain ⟨y,rfl⟩ := (c.iso hy F').surjective y
      erw [← c.tensor,ht,ht,ht,WD.operator_tensor,d.tensor]
    · exact hdis _ (fun _ _ => rfl)
  obtain ⟨a,ha⟩ := hop.exists_group e.closed
  refine ⟨a,?_,fun hx _ F x => ?_⟩
  · obtain ⟨X,hx,hk⟩ := detector e.closed
    change a * (component C p i)⁻¹ ∈ (idComp k G).subgroupOf G
    rw [← hk,MonoidHom.mem_ker,map_mul,ha _ hx,hdis hx hk.ge,
      ← map_mul,mul_inv_cancel,map_one]
  · rw [ha _ hx,ht]

omit e [IsAlgClosed k] in
theorem ext_iso (h :
    ∀ {X : FRep k G} (hx : X.Algebraic) {D} (F : C.Frame (X.comp p) D),
      c.iso hx F = d.iso hx F) : c = d := by
  cases c
  cases d
  congr
  funext X hx D F
  exact h hx F

omit e [IsAlgClosed k] in
theorem act_apply (a : G) (ha : a.val ∈ idComp k G)
    {X : FRep k G} (hx : X.Algebraic) {D} (F : C.Frame (X.comp p) D) (x : D) :
    (c.act a ha).iso hx F x = X.ρ a (c.iso hx F x) := rfl

theorem transitive : ∃ (a : G) (ha : a.val ∈ idComp k G), c.act a ha = d := by
  obtain ⟨a,ha,h⟩ := c.transition d e (.inr 0)
  have ha' : a.val ∈ idComp k G := by simpa [component] using ha
  refine ⟨a,ha',ext_iso _ _ (fun hx _ F => LinearEquiv.ext fun x => ?_)⟩
  rw [act_apply,h,WD.zero_operator]
  rfl

/-- The group operators in tensor coordinates. -/
def read : G :=
  (c.transition c e i).choose

theorem read_component :
    (c.read e i).val * (component C p i).val⁻¹ ∈ idComp k G :=
  (c.transition c e i).choose_spec.1

theorem exp_mem (t : k) : (c.read e (.inr t)).val ∈ idComp k G := by
  simpa [component] using c.read_component e (.inr t)

theorem read_action {X : FRep k G} (hx : X.Algebraic)
    {D} (F : C.Frame (X.comp p) D) (x : D) :
    X.ρ (c.read e i) (c.iso hx F x) = c.iso hx F (D.operator i x) :=
  (c.transition c e i).choose_spec.2 hx F x

omit e [IsAlgClosed k] in
theorem group_ext {D} (F : C.Frame ((taut G).comp p) D) {a b : G}
    (h : ∀ x, (taut G).ρ a (c.iso (taut_algebraic G) F x) =
      (taut G).ρ b (c.iso (taut_algebraic G) F x)) : a = b := by
  refine taut_faithful (LinearMap.ext fun y => ?_)
  obtain ⟨x,rfl⟩ := (c.iso (taut_algebraic G) F).surjective y
  exact h x

theorem read_act (a : G) (ha : a.val ∈ idComp k G) :
    (c.act a ha).read e i = a * c.read e i * a⁻¹ := by
  obtain ⟨D,⟨F⟩⟩ := e.adm (taut_algebraic G)
  rw [eq_mul_inv_iff_mul_eq]
  refine c.group_ext F (fun x => ?_)
  rw [map_mul, map_mul, End.mul_apply, End.mul_apply, c.read_action,
    ← c.act_apply a ha, (c.act a ha).read_action, act_apply]

/-- In particular a Weil homomorphism. -/
def r : W →* G where
  toFun w := c.read e (.inl w)
  map_one' := by
    obtain ⟨D,⟨F⟩⟩ := e.adm (taut_algebraic G)
    refine c.group_ext F (fun x => ?_)
    rw [map_one,c.read_action,WD.operator,map_one]; rfl
  map_mul' w v := by
    obtain ⟨D,⟨F⟩⟩ := e.adm (taut_algebraic G)
    refine c.group_ext F (fun x => ?_)
    rw [map_mul,End.mul_apply,c.read_action,c.read_action,c.read_action,
      WD.operator, map_mul]; rfl

theorem conjugate :
    ∃ a : G, a.val ∈ idComp k G ∧
    ∀ i, d.read e i = a * c.read e i * a⁻¹ := by
  obtain ⟨a,ha,rfl⟩ := c.transitive d e
  exact ⟨a,ha,fun i => c.read_act e i a ha⟩

end Coordinates
end OAI.NumberTheory.Langlands.GM
