module

public import OAI.NumberTheory.Langlands.WeilDegree.Degree
public import OAI.NumberTheory.Langlands.FRep.OpenKer

/-!
# Weil–Deligne pairs

Basic definitions. We use **arithmetic** degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

/-- A Weil–Deligne pair over `k` with Weil group `W` (P7 def:WD).

We intentionally do **not** use `extends FRep`, to avoid accidentally
weakening statements by dot notation fallback (e.g. if an import is
missing). Instead, `D.r` is the underlying Weil representation and
`D` coerces as a sort to its carrier. Thus `D.r.ρ` for its action. -/
structure WD (k W : Type) [Field k] [CharZero k]
    [Group W] [TopologicalSpace W] [WeilDegree W] where
  /-- Underlying representation of the Weil group -/
  r : FRep k W
  /-- Monodromy -/
  N : Module.End k r
  nilpotent : IsNilpotent N
  relation (g : W) (x : r) :
    r.ρ g (N x) = (q W : k) ^ deg g • N (r.ρ g x)
  openKer : r.OpenKer

namespace WD

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D D' D'' : WD k W)

instance : CoeSort (WD k W) Type := ⟨fun D => D.r⟩

/-- A morphism of Weil–Deligne pairs. -/
structure Hom where
  r : D.r.Hom D'.r
  map_N' (x : D) : r (D.N x) = D'.N (r x)

/-- An isomorphism of Weil–Deligne pairs. -/
structure Equiv where
  r : D.r.Equiv D'.r
  map_N' (x : D) : r (D.N x) = D'.N (r x)

/-- Isomorphic pairs. -/
def Iso : Prop := Nonempty (D.Equiv D')

variable {D D' D''}

namespace Hom

theorem r_injective : Function.Injective (r : D.Hom D' → _) := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

instance : FunLike (D.Hom D') D D' where
  coe f := f.r
  coe_injective := DFunLike.coe_injective.comp r_injective

instance : LinearMapClass (D.Hom D') k D D' where
  map_add f := map_add f.r
  map_smulₛₗ f := map_smulₛₗ f.r

@[ext] theorem ext {f g : D.Hom D'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

variable (f : D.Hom D')

@[simp] theorem coe_r : ⇑f.r = f := rfl

theorem map_N (x : D) : f (D.N x) = D'.N (f x) := f.map_N' x

theorem intertwine (g : W) (x : D) : f (D.r.ρ g x) = D'.r.ρ g (f x) :=
  f.r.isIntertwining _ _ _ _

def id (D : WD k W) : D.Hom D := ⟨.id _, fun _ => rfl⟩

def comp (g : D'.Hom D'') (f : D.Hom D') : D.Hom D'' :=
  ⟨g.r.comp f.r, fun x => (congrArg g (f.map_N x)).trans (g.map_N _)⟩

@[simp] theorem id_apply (x : D) : id D x = x := rfl
@[simp] theorem comp_apply (g : D'.Hom D'') (x : D) : g.comp f x = g (f x) := rfl

end Hom

namespace Equiv

theorem r_injective : Function.Injective (r : D.Equiv D' → _) := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

instance : EquivLike (D.Equiv D') D D' where
  coe f := f.r
  inv f := f.r.symm
  left_inv f := f.r.symm_apply_apply
  right_inv f := f.r.apply_symm_apply
  coe_injective' _ _ h _ := r_injective (DFunLike.coe_injective h)

instance : LinearEquivClass (D.Equiv D') k D D' where
  map_add f := map_add f.r
  map_smulₛₗ f := map_smulₛₗ f.r

@[ext] theorem ext {f g : D.Equiv D'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

variable (f : D.Equiv D')

@[simp] theorem coe_r : ⇑f.r = f := rfl

def toHom : D.Hom D' := ⟨f.r.toIntertwiningMap, f.map_N'⟩

@[simp] theorem coe_toHom : ⇑f.toHom = f := rfl

theorem map_N (x : D) : f (D.N x) = D'.N (f x) := f.map_N' x

theorem intertwine (g : W) (x : D) : f (D.r.ρ g x) = D'.r.ρ g (f x) :=
  f.toHom.intertwine g x

theorem injective : Function.Injective f := EquivLike.injective f
theorem surjective : Function.Surjective f := EquivLike.surjective f
theorem bijective : Function.Bijective f := EquivLike.bijective f

def refl (D : WD k W) : D.Equiv D := ⟨.refl _, fun _ => rfl⟩

def symm : D'.Equiv D where
  r := f.r.symm
  map_N' x := by
    apply EquivLike.injective f.r
    rw [f.r.apply_symm_apply, f.map_N', f.r.apply_symm_apply]

def trans (g : D'.Equiv D'') : D.Equiv D'' :=
  ⟨f.r.trans g.r, (g.toHom.comp f.toHom).map_N'⟩

@[simp] theorem refl_apply (x : D) : refl D x = x := rfl

@[simp] theorem symm_apply_apply (x : D) : f.symm (f x) = x :=
  f.r.symm_apply_apply x

@[simp] theorem apply_symm_apply (x : D') : f (f.symm x) = x :=
  f.r.apply_symm_apply x

@[simp] theorem trans_apply (g : D'.Equiv D'') (x : D) : f.trans g x = g (f x) := rfl

/-- Construct from an intertwining linear equivalence. -/
def ofLinear (e : D ≃ₗ[k] D')
    (hw : ∀ g x, e (D.r.ρ g x) = D'.r.ρ g (e x))
    (hN : ∀ x, e (D.N x) = D'.N (e x)) : D.Equiv D' where
  r := .mk e (fun g => LinearMap.ext (hw g))
  map_N' := hN

/-- Construct from a bijective morphism. -/
def ofBijective (f : D.Hom D') (hf : Function.Bijective f) : D.Equiv D' :=
  ofLinear (LinearEquiv.ofBijective f.r.toLinearMap hf) f.intertwine f.map_N

include f in
theorem iso : D.Iso D' := ⟨f⟩

end Equiv

namespace Iso

@[refl, simp] theorem refl (D : WD k W) : D.Iso D := ⟨.refl _⟩

@[symm] theorem symm : D.Iso D' → D'.Iso D
  | ⟨e⟩ => e.symm.iso

theorem trans : D.Iso D' → D'.Iso D'' → D.Iso D''
  | ⟨e⟩, ⟨f⟩ => (e.trans f).iso

instance : Trans (@Iso k W _ _ _ _ _) Iso Iso := ⟨trans⟩

theorem r : D.Iso D' → D.r.Iso D'.r
  | ⟨e⟩ => ⟨e.r⟩

end Iso

/-- Short exact sequence of pairs. -/
structure ShortExact (i : D.Hom D') (p : D'.Hom D'') : Prop where
  injective : Function.Injective i
  surjective : Function.Surjective p
  exact : Function.Exact i p

theorem ShortExact.r {i : D.Hom D'} {p : D'.Hom D''} (h : ShortExact i p) :
    FRep.ShortExact i.r p.r := ⟨h.injective, h.surjective, h.exact⟩

/-- Exists short exact sequence. -/
def SES (D D' D'' : WD k W) : Prop := ∃ (i : D.Hom D') (p : D'.Hom D''), ShortExact i p

theorem SES.r : D.SES D' D'' → D.r.SES D'.r D''.r
  | ⟨i, p, h⟩ => ⟨i.r, p.r, h.r⟩

end WD

end OAI.NumberTheory.Langlands
