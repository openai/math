module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Coact
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Fallback
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import OAI.NumberTheory.Transcendence.Deep.Lisse.Near

/-!
# Tensor product of sheaf modules

We give `M.tensor N` with stalks the tensor products, and universal
pairing `M.tmul N`. To construct the sheaf we give a coaction,
using that `Site.G` carries pointwise bilinear maps to bilinear maps.

Like many sheaf constructions, the stalk type is reducible. In particular,
the usual tensor product notation `x ⊗ₜ[R p] y` is available. For `simp`,
beware that discrimination-tree indexing doesn't always identify
`M.tensor N p` with `M p ⊗[R p] N p`. `rw` or `simp -index only` may help.
For new definitions, e.g. maps between tensors, for best results try to
add simp lemmas computing the stalk attribute itself (e.g. the linear map)
rather than the application.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open Site
open scoped TensorProduct

variable {X : Site} {R : RingSh X}

namespace Tensor

variable (M : ModSh R) (N : ModSh R)

def delta (p : X.pt) :
    M p ⊗[R p] N p →ₛₗ[R.coact p] G (fun q ↦ M q ⊗[R q] N q) p :=
  (TensorProduct.lift (G.mapBilinear (fun q ↦ TensorProduct.mk (R q) (M q) (N q)))).comp
    (TensorProduct.map (M.coact p) (N.coact p))

lemma delta_tmul (p : X.pt) (x : M p) (y : N p) :
    delta M N p (x ⊗ₜ[R p] y) =
      G.map₂ (fun q a b ↦ a ⊗ₜ[R q] b) (M.coact p x) (N.coact p y) := by
  rw [delta, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
  exact G.mapBilinear_apply ..

lemma coaction : G.IsCoaction (fun p ↦ delta M N p) := by
  refine ModSh.isCoaction_of_span _ _
    (fun p ↦ TensorProduct.span_tmul_eq_top (R p) (M p) (N p)) ?_
  rintro p _ ⟨x, y, rfl⟩
  exact coherentAt_of_map₂ _ M.sheets N.sheets (fun q a b ↦ a ⊗ₜ[R q] b)
    (delta_tmul M N) p x y

end Tensor

section

variable (M : ModSh R) (N : ModSh R)

abbrev tensor : ModSh R :=
  ofCoact _ (Tensor.coaction M N)

lemma coact_tmul (p : X.pt) (x : M p) (y : N p) :
    (M.tensor N).coact p (x ⊗ₜ[R p] y) =
      G.map₂ (fun q a b ↦ a ⊗ₜ[R q] b) (M.coact p x) (N.coact p y) := by
  unfold tensor; rw [coact_ofCoact]
  exact Tensor.delta_tmul M N p x y

lemma map₂_tmul :
    M.sheets.Map₂ N.sheets (M.tensor N).sheets (fun p x y ↦ x ⊗ₜ[R p] y) :=
  (Sheets.map₂_iff_coact ..).mpr (coact_tmul M N)

def tmul : M.Pairing N (M.tensor N) where
  stalk p := TensorProduct.mk (R p) (M p) (N p)
  good := map₂_tmul M N

@[simp] lemma tmul_stalk (p : X.pt) :
    M.tmul N p = TensorProduct.mk (R p) (M p) (N p) := rfl

lemma tmul_apply (p : X.pt) (x : M p) (y : N p) :
    M.tmul N p x y = x ⊗ₜ[R p] y := rfl

end

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

/-- Test a morphism from tensor product on generators. -/
lemma tensor_map_iff (f : ∀ p, M p ⊗[R p] N p →ₗ[R p] P p) :
    (M.tensor N).sheets.Map P.sheets (fun p ↦ f p) ↔
      M.sheets.Map₂ N.sheets P.sheets (fun p x y ↦ f p (x ⊗ₜ[R p] y)) := by
  constructor
  · intro h _ _ _ hx hy
    exact h (map₂_tmul M N hx hy)
  · exact (M.tensor N).map_of_span₂ P (RingSh.Hom.id R) f (map₂_tmul M N)
      (fun p ↦ TensorProduct.span_tmul_eq_top (R p) (M p) (N p))

def Pairing.lift (b : M.Pairing N P) : (M.tensor N).Hom P where
  stalk p := TensorProduct.lift (b p)
  good := (tensor_map_iff _).mpr (by simp only [TensorProduct.lift.tmul]; exact b.good)

@[simp] lemma Pairing.lift_stalk (b : M.Pairing N P) (p : X.pt) :
    b.lift p = TensorProduct.lift (b p) := rfl

lemma Pairing.lift_tmul (b : M.Pairing N P)
    (p : X.pt) (x : M p) (y : N p) :
    b.lift p (x ⊗ₜ[R p] y) = b p x y :=
  TensorProduct.lift.tmul x y

def Hom.curry (f : (M.tensor N).Hom P) : M.Pairing N P where
  stalk p := TensorProduct.curry (f p)
  good := (tensor_map_iff _).mp f.good

@[simp] lemma Hom.curry_apply (f : (M.tensor N).Hom P) (p : X.pt) (x : M p) (y : N p) :
    f.curry p x y = f p (x ⊗ₜ[R p] y) := rfl

lemma Hom.tensor_ext {f g : (M.tensor N).Hom P}
    (h : ∀ p (x : M p) (y : N p), f p (x ⊗ₜ[R p] y) = g p (x ⊗ₜ[R p] y)) :
    f = g :=
  Hom.ext (funext fun p ↦ TensorProduct.ext' (h p))

@[simp] lemma Hom.lift_curry (f : (M.tensor N).Hom P) : f.curry.lift = f :=
  Hom.tensor_ext (by intro p x y; rw [Pairing.lift_tmul]; rfl)

@[simp] lemma Pairing.curry_lift (b : M.Pairing N P) : b.lift.curry = b := by
  ext
  simp

variable {M' : ModSh R} {N' : ModSh R}

def Hom.tensor (f : M.Hom M') (g : N.Hom N') :
    (M.tensor N).Hom (M'.tensor N') where
  stalk p := TensorProduct.map (f p) (g p)
  good := (tensor_map_iff _).mpr (by
    simp only [TensorProduct.map_tmul]
    exact fun _ _ _ hx hy ↦ map₂_tmul M' N' (f.good hx) (g.good hy))

@[simp] lemma Hom.tensor_stalk (f : M.Hom M') (g : N.Hom N') (p : X.pt) :
    f.tensor g p = TensorProduct.map (f p) (g p) := rfl

lemma Hom.tensor_tmul (f : M.Hom M') (g : N.Hom N')
    (p : X.pt) (x : M p) (y : N p) :
    f.tensor g p (x ⊗ₜ[R p] y) = f p x ⊗ₜ[R p] g p y :=
  TensorProduct.map_tmul ..

lemma Hom.tensor_id (M : ModSh R) (N : ModSh R) :
    (Hom.id M).tensor (Hom.id N) = Hom.id (M.tensor N) :=
  Hom.tensor_ext (by simp)

lemma Hom.tensor_comp {M'' : ModSh R} {N'' : ModSh R}
    (f' : M'.Hom M'') (g' : N'.Hom N'') (f : M.Hom M') (g : N.Hom N') :
    (f'.comp f).tensor (g'.comp g) = (f'.tensor g').comp (f.tensor g) :=
  Hom.tensor_ext (by simp)

def Equiv.tensor (f : M.Equiv M') (g : N.Equiv N') :
    (M.tensor N).Equiv (M'.tensor N') where
  stalk p := TensorProduct.congr (f p) (g p)
  good := (f.toHom.tensor g.toHom).good

@[simp] lemma Equiv.tensor_stalk (f : M.Equiv M') (g : N.Equiv N') (p : X.pt) :
    f.tensor g p = TensorProduct.congr (f p) (g p) := rfl

section Equivalences

variable (M N P)

def tensorLid : (R.self.tensor M).Equiv M where
  stalk p := TensorProduct.lid (R p) (M p)
  good := (tensor_map_iff (M := R.self) (fun p ↦ (TensorProduct.lid (R p) (M p)).toLinearMap)).mpr
    (fun _ _ _ hx hy ↦ (M.good_smul hx hy).congr fun _ _ ↦
      (TensorProduct.lid_tmul ..).symm)

def tensorRid : (M.tensor R.self).Equiv M where
  stalk p := TensorProduct.rid (R p) (M p)
  good := (tensor_map_iff (N := R.self) (fun p ↦ (TensorProduct.rid (R p) (M p)).toLinearMap)).mpr
    (fun _ _ _ hx hy ↦ (M.good_smul hy hx).congr fun _ _ ↦
      (TensorProduct.rid_tmul ..).symm)

def tensorComm : (M.tensor N).Equiv (N.tensor M) where
  stalk p := TensorProduct.comm (R p) (M p) (N p)
  good := (tensor_map_iff (fun p ↦ (TensorProduct.comm (R p) (M p) (N p)).toLinearMap)).mpr
    (fun _ _ _ hx hy ↦ (map₂_tmul N M hy hx).congr fun _ _ ↦
      (TensorProduct.comm_tmul ..).symm)

def tensorAssoc : ((M.tensor N).tensor P).Equiv (M.tensor (N.tensor P)) where
  stalk p := TensorProduct.assoc (R p) (M p) (N p) (P p)
  good := by
    apply ((M.tensor N).tensor P).map_of_span₂ (M.tensor (N.tensor P)) (RingSh.Hom.id R)
      (fun p ↦ (TensorProduct.assoc (R p) (M p) (N p) (P p)).toLinearMap)
      (a := M.sheets.prod N.sheets) (b := P.sheets)
      (g := fun p xy z ↦ (xy.1 ⊗ₜ[R p] xy.2) ⊗ₜ[R p] z)
      (fun _ _ _ hxy hz ↦ map₂_tmul _ _ (map₂_tmul M N hxy.1 hxy.2) hz)
    · intro p
      refine top_unique ?_
      rintro t -
      change _ ⊗[_] _ at t
      induction t with
      | add _ _ a b => exact Submodule.add_mem _ a b
      | tmul w z =>
        change M p ⊗[R p] N p at w
        induction w with
        | add _ _ a b => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ a b
        | tmul x y => exact Submodule.subset_span ⟨(x, y), z, rfl⟩
    · intro _ _ _ hxy hz
      exact (map₂_tmul M _ hxy.1 (map₂_tmul N P hxy.2 hz)).congr
        (fun _ _ ↦ (TensorProduct.assoc_tmul ..).symm)

@[simp] lemma tensorLid_stalk (p : X.pt) : M.tensorLid p = TensorProduct.lid _ _ := rfl
@[simp] lemma tensorRid_stalk (p : X.pt) : M.tensorRid p = TensorProduct.rid _ _ := rfl
@[simp] lemma tensorComm_stalk (p : X.pt) : M.tensorComm N p = TensorProduct.comm _ _ _ := rfl
@[simp] lemma tensorAssoc_stalk (p : X.pt) :
    M.tensorAssoc N P p = TensorProduct.assoc _ _ _ _ := rfl

end Equivalences

/-! ## Semilinear maps on tensors -/

namespace Map

variable {Y : Site} {S : RingSh Y} {f : Geom X Y}
  {φ : RingSh.Map f S R}
  {A : ModSh S} {B : ModSh S}

lemma tensor_map_iff (g : ∀ p, A (f p) ⊗[S (f p)] B (f p) →ₛₗ[φ p] M p) :
    (f.pullSheets (A.tensor B).sheets).Map M.sheets (fun p ↦ g p) ↔
      (f.pullSheets A.sheets).Map₂ (f.pullSheets B.sheets) M.sheets
        (fun p x y ↦ g p (x ⊗ₜ[S (f p)] y)) := by
  constructor
  · intro h _ _ _ hx hy
    exact h (f.pull_map₂ (map₂_tmul A B) hx hy)
  · exact (f.pullMod (A.tensor B)).map_of_span₂ M φ.toHom g (f.pull_map₂ (map₂_tmul A B))
      (fun p ↦ TensorProduct.span_tmul_eq_top (S (f p)) (A (f p)) (B (f p)))

def tensor (u : Map φ A M) (v : Map φ B N) : Map φ (A.tensor B) (M.tensor N) where
  stalk p := TensorProduct.map (u p) (v p)
  good := (tensor_map_iff _).mpr (fun _ _ _ hx hy ↦
    (map₂_tmul M N (u.good hx) (v.good hy)).congr fun _ _ ↦ (TensorProduct.map_tmul ..).symm)

@[simp] lemma tensor_stalk (u : Map φ A M) (v : Map φ B N) (p : X.pt) :
    u.tensor v p = TensorProduct.map (u p) (v p) := rfl

lemma tensor_tmul (u : Map φ A M) (v : Map φ B N)
    (p : X.pt) (x : A (f p)) (y : B (f p)) :
    u.tensor v p (x ⊗ₜ[S (f p)] y) = u p x ⊗ₜ[R p] v p y :=
  TensorProduct.map_tmul ..

lemma tensor_ext {g h : Map φ (A.tensor B) M}
    (e : ∀ p (x : A (f p)) (y : B (f p)), g p (x ⊗ₜ[S (f p)] y) = h p (x ⊗ₜ[S (f p)] y)) :
    g = h :=
  Map.ext (funext fun p ↦ TensorProduct.ext' (e p))

end Map

namespace Pairing

variable (b : M.Pairing N P) {P' : ModSh R}

def flip : N.Pairing M P where
  stalk p := (b p).flip
  good _ _ _ hx hy := b.good hy hx

def precomp (f : M'.Hom M) (g : N'.Hom N) : M'.Pairing N' P where
  stalk p := (b p).compl₁₂ (f p) (g p)
  good _ _ _ hx hy := b.good (f.good hx) (g.good hy)

def postcomp (f : P.Hom P') : M.Pairing N P' where
  stalk p := (b p).compr₂ (f p)
  good _ _ _ hx hy := f.good (b.good hx hy)

@[simp] lemma flip_stalk (p : X.pt) : b.flip p = (b p).flip := rfl

@[simp] lemma precomp_stalk (f : M'.Hom M) (g : N'.Hom N) (p : X.pt) :
    b.precomp f g p = (b p).compl₁₂ (f p) (g p) := rfl

@[simp] lemma postcomp_stalk (f : P.Hom P') (p : X.pt) :
    b.postcomp f p = (b p).compr₂ (f p) := rfl

def smul (M : ModSh R) : R.self.Pairing M M where
  stalk p := LinearMap.lsmul (R p) (M p)
  good _ _ _ := M.good_smul

@[simp] lemma smul_stalk (p : X.pt) : smul M p = LinearMap.lsmul (R p) (M p) := rfl

def applySections (x : M.Sections) : N.Hom P where
  stalk p := b p (x p ())
  good _ _ hy := b.good (x.isGlobal _) hy

@[simp] lemma applySections_stalk (x : M.Sections) (p : X.pt) :
    b.applySections x p = b p (x p ()) := rfl

variable {D : X.pt → Type*}

def over (d : Sheets D) :
    M.Over d →ₗ[R.Over d] N.Over d →ₗ[R.Over d] P.Over d := by
  refine LinearMap.mk₂ _ (fun s t ↦
    ⟨fun p x ↦ b p (s p x) (t p x), fun _ _ h ↦ b.good (s.map h) (t.map h)⟩)
    ?_ ?_ ?_ ?_
  · intro _ _ _; ext p x; exact map_add ((b p).flip _) _ _
  · intro _ _ _; ext p x; exact map_smul ((b p).flip _) _ _
  · intro _ _ _; ext p x; exact map_add (b p _) _ _
  · intro _ _ _; ext p x; exact map_smul (b p _) _ _

def sections : M.Sections →ₗ[R.Sections] N.Sections →ₗ[R.Sections] P.Sections :=
  b.over _

def sec (U : X.Obj) :
    M.Sec U →ₗ[R.Sec U] N.Sec U →ₗ[R.Sec U] P.Sec U :=
  b.over _

@[simp] lemma over_apply {d : Sheets D} (s : M.Over d) (t : N.Over d) (p : X.pt) (x : D p) :
    b.over d s t p x = b p (s p x) (t p x) := rfl

@[simp] lemma sections_apply (s : M.Sections) (t : N.Sections) (p : X.pt) (x : Unit) :
    b.sections s t p x = b p (s p x) (t p x) := rfl

@[simp] lemma sec_apply {U : X.Obj} (s : M.Sec U) (t : N.Sec U) (p : X.pt) (x : X.ptOver U p) :
    b.sec U s t p x = b p (s p x) (t p x) := rfl

def rawMap : M.Raw →ₗ[R.Raw] N.Raw →ₗ[R.Raw] P.Raw :=
  LinearMap.mk₂ _ (fun s t p ↦ b p (s p) (t p))
    (fun _ _ _ ↦ funext fun p ↦ map_add ((b p).flip _) _ _)
    (fun _ _ _ ↦ funext fun p ↦ map_smul ((b p).flip _) _ _)
    (fun _ _ _ ↦ funext fun p ↦ map_add (b p _) _ _)
    (fun _ _ _ ↦ funext fun p ↦ map_smul (b p _) _ _)

@[simp] lemma rawMap_apply (s : M.Raw) (t : N.Raw) (p : X.pt) :
    b.rawMap s t p = b p (s p) (t p) := rfl

end Pairing

end OAI.NumberTheory.Transcendence.ModSh
