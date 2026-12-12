module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Restrict
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
import OAI.NumberTheory.Transcendence.Geo.ModSh.Coact

/-!
# The base-change predicate for ringed site modules

A semilinear map exhibits pullback iff it does so on each point.
Here we use this pointwise condition to define `ModSh.Map.IsBC` and
deduce the universal property (`lift`, `liftMap`).

Whenever possible, it's helpful to use this predicate rather than
actual pullbacks. E.g. to base change a map, see `IsBC.baseChange`
or `IsBC.baseChangeMap`; to compare two models, see `IsBC.liftEquiv`.

See also `ModSh.Pull` for existence of pullbacks, `ModSh.Push` for
pushforwards.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}
  {M : ModSh R} {M' : ModSh R}
  {N : ModSh S} {N' : ModSh S}
  {P : ModSh T}
  {f : Geom X Y} {g : Geom Y Z}
  {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {u : Map φ N M} {v : Map ψ P N}

def IsBC (u : Map φ N M) : Prop :=
  ∀ p, OAI.NumberTheory.Transcendence.IsBC (φ p) (u p)

lemma IsBC.stalk' (h : u.IsBC) (p : X.pt) (q : Y.pt) (e : f p = q) :
    OAI.NumberTheory.Transcendence.IsBC (φ.stalk' p q e) (u.stalk' p q e) := by
  subst q
  exact h p

lemma isBC_iff_bijective (u : Map φ N M) (h : ∀ p, Bijective (φ p)) :
    u.IsBC ↔ ∀ p, Bijective (u p) :=
  forall_congr' fun p ↦ OAI.NumberTheory.Transcendence.IsBC.iff_bijective _ (h p)

lemma isBC_id (M : ModSh R) : (id M).IsBC :=
  fun _ ↦ OAI.NumberTheory.Transcendence.IsBC.id

lemma isBC_ofId_iff (v : M.Hom M') :
    (ofId v).IsBC ↔ ∀ p, Bijective (v p) :=
  (ofId v).isBC_iff_bijective (fun _ ↦ bijective_id)

lemma isBC_pull (f : Geom X Y) (N : ModSh S) :
    (pull f N).IsBC :=
  fun _ ↦ OAI.NumberTheory.Transcendence.IsBC.id

lemma _root_.OAI.NumberTheory.Transcendence.RingSh.Map.isBC_toMod (φ : RingSh.Map f S R) :
    φ.toMod.IsBC :=
  fun p ↦ OAI.NumberTheory.Transcendence.IsBC.ringHom (φ p)

lemma IsBC.comp_iff (hv : v.IsBC) (u : Map φ N M) :
    (u.comp v).IsBC ↔ u.IsBC :=
  forall_congr' fun p ↦ (hv (f p)).comp_iff (u p)

lemma IsBC.comp (hu : u.IsBC) (hv : v.IsBC) :
    (u.comp v).IsBC := (hv.comp_iff u).mpr hu

lemma precomp_isBC_iff (u : Map φ N M) (w : N'.Hom N)
    (hw : ∀ p, Bijective (w (f p))) :
    (u.precomp w).IsBC ↔ u.IsBC :=
  forall_congr' fun p ↦ ((OAI.NumberTheory.Transcendence.IsBC.iff_bijective_id _).mpr (hw p)).comp_iff (u p)

lemma IsBC.postcomp_iff (hu : u.IsBC) (w : M.Hom M') :
    (u.postcomp w).IsBC ↔ ∀ p, Bijective (w p) :=
  forall_congr' fun p ↦ ((hu p).comp_iff (w p)).trans (OAI.NumberTheory.Transcendence.IsBC.iff_bijective_id _)

lemma IsBC.postcomp (hu : u.IsBC) (w : M.Hom M') (hw : ∀ p, Bijective (w p)) :
    (u.postcomp w).IsBC :=
  (hu.postcomp_iff w).mpr hw

lemma isBC_castBase (u : Map φ N M) {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) :
    (u.castBase φ' e h).IsBC ↔ u.IsBC := by
  subst f'; obtain rfl := RingSh.Map.ext_raw h; rfl

lemma IsBC.congr (hu : u.IsBC) {f' : Geom X Y} {φ' : RingSh.Map f' S R} {u' : Map φ' N M}
    (e : f = f') (eφ : ∀ s, φ.rawMap s = φ'.rawMap s) (eu : ∀ s, u.rawMap s = u'.rawMap s) :
    u'.IsBC := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw eφ
  obtain rfl := ext_raw eu
  exact hu

namespace IsBC

lemma ext (hv : v.IsBC) {u u' : Map φ N M}
    (h : ∀ p x, u p (v (f p) x) = u' p (v (f p) x)) : u = u' :=
  Map.ext (funext fun p ↦ (hv (f p)).ext (h p))

lemma ext_raw (hv : v.IsBC) {u u' : Map φ N M}
    (h : ∀ s, u.rawMap (v.rawMap s) = u'.rawMap (v.rawMap s)) : u = u' := by
  have he : u.comp v = u'.comp v := Map.ext_raw h
  refine hv.ext fun p x ↦ ?_
  change (u.comp v) p x = (u'.comp v) p x
  rw [he]

lemma ext_hom (hu : u.IsBC) {w w' : M.Hom M'}
    (h : ∀ p x, w p (u p x) = w' p (u p x)) : w = w' :=
  Hom.ext (funext fun p ↦ (hu p).ext (h p))

lemma ext_raw_hom (hu : u.IsBC) {w w' : M.Hom M'}
    (h : ∀ s, w.rawMap (u.rawMap s) = w'.rawMap (u.rawMap s)) : w = w' := by
  have he : ofId w = ofId w' := hu.ext_raw h
  exact congrArg toId he

/-- Universal property on the same site. -/
def lift (hu : u.IsBC) (w : Map φ N M') : M.Hom M' where
  stalk p := (hu p).lift (w p)
  good := by
    apply M.map_of_span M' (RingSh.Hom.id R) (fun p ↦ (hu p).lift (w p)) u.good
      (fun p ↦ (hu p).span_range)
    exact fun _ _ hs ↦ (w.good hs).congr (fun p _ ↦ ((hu p).lift_apply _ _).symm)

lemma lift_apply (hu : u.IsBC) (w : Map φ N M') (p : X.pt) (x : N (f p)) :
    hu.lift w p (u p x) = w p x :=
  (hu p).lift_apply _ _

lemma lift_rawMap (hu : u.IsBC) (w : Map φ N M') (s : N.Raw) :
    (hu.lift w).rawMap (u.rawMap s) = w.rawMap s :=
  funext fun p ↦ hu.lift_apply w p _

lemma postcomp_lift (hu : u.IsBC) (w : Map φ N M') :
    u.postcomp (hu.lift w) = w :=
  Map.ext_raw (hu.lift_rawMap w)

lemma iff_lift_bijective (hu : u.IsBC) (w : Map φ N M') :
    w.IsBC ↔ ∀ p, Bijective (hu.lift w p) :=
  forall_congr' fun p ↦ (hu p).iff_lift_bijective _

def homEquiv (hu : u.IsBC) (M' : ModSh R) : M.Hom M' ≃ Map φ N M' where
  toFun := u.postcomp
  invFun := hu.lift
  left_inv w := hu.ext_hom (hu.lift_apply (u.postcomp w))
  right_inv := hu.postcomp_lift

/-- Any two models of the base-changed module are canonically equivalent. -/
def liftEquiv (hu : u.IsBC) {w : Map φ N M'} (hw : w.IsBC) :
    M.Equiv M' :=
  ModSh.Equiv.ofBijective _ ((hu.iff_lift_bijective w).mp hw)

lemma liftEquiv_apply (hu : u.IsBC) {w : Map φ N M'} (hw : w.IsBC)
    (p : X.pt) (x : N (f p)) :
    hu.liftEquiv hw p (u p x) = w p x := hu.lift_apply w p x

lemma liftEquiv_symm_apply (hu : u.IsBC) {w : Map φ N M'} (hw : w.IsBC)
    (p : X.pt) (x : N (f p)) :
    (hu.liftEquiv hw p).symm (w p x) = u p x := by
  rw [← hu.liftEquiv_apply hw p x, LinearEquiv.symm_apply_apply]

lemma liftEquiv_symm (hu : u.IsBC) {w : Map φ N M'} (hw : w.IsBC) :
    (hu.liftEquiv hw).symm = hw.liftEquiv hu := by
  have he : (hu.liftEquiv hw).symm.toHom = (hw.liftEquiv hu).toHom :=
    hw.ext_hom (fun p x ↦
      (hu.liftEquiv_symm_apply hw p x).trans (hw.liftEquiv_apply hu p x).symm)
  ext p x
  exact congrArg (fun g : M'.Hom M ↦ g p x) he

/-- Cartesian universal property: lift over an arbitrary ringed site
map. For a composite only propositionally equal, use `castBase` first. -/
def liftMap (hv : v.IsBC) (φ : RingSh.Map f S R)
    (w : Map (φ.comp ψ) P M) : Map φ N M where
  stalk p := (hv (f p)).liftₛₗ (φ p) (w p)
  good := by
    let t p := (hv (f p)).liftₛₗ (φ p) (w p)
    refine (f.pullMod N).map_of_span M φ.toHom t (f.pull_map v.good)
      (fun p ↦ (hv (f p)).span_range) ?_
    rw [← Geom.pull_comp]
    exact fun _ _ hs ↦ (w.good hs).congr
      (fun p _ ↦ ((hv (f p)).liftₛₗ_apply (φ p) (w p) _).symm)

lemma liftMap_apply (hv : v.IsBC) (w : Map (φ.comp ψ) P M)
    (p : X.pt) (x : P (g (f p))) :
    hv.liftMap φ w p (v (f p) x) = w p x :=
  (hv (f p)).liftₛₗ_apply _ _ _

lemma liftMap_rawMap (hv : v.IsBC) (w : Map (φ.comp ψ) P M) (s : P.Raw) :
    (hv.liftMap φ w).rawMap (v.rawMap s) = w.rawMap s :=
  funext fun p ↦ hv.liftMap_apply w p _

lemma liftMap_comp (hv : v.IsBC) (w : Map (φ.comp ψ) P M) :
    (hv.liftMap φ w).comp v = w := Map.ext_raw (hv.liftMap_rawMap w)

lemma liftMap_iff (hv : v.IsBC) (w : Map (φ.comp ψ) P M) :
    (hv.liftMap φ w).IsBC ↔ w.IsBC := by
  rw [← hv.comp_iff, hv.liftMap_comp]

def mapEquiv (hv : v.IsBC) (φ : RingSh.Map f S R) (M : ModSh R) :
    Map φ N M ≃ Map (φ.comp ψ) P M where
  toFun u := u.comp v
  invFun := hv.liftMap φ
  left_inv u := hv.ext (hv.liftMap_apply (u.comp v))
  right_inv := hv.liftMap_comp

/-- Base change a map `a` along `φ`.

Here `u` exhibits `M` as the pullback of `N`. In the most common use
`u'` will also exhibit `M'` as the pullback of `N'`, but this isn't
required to construct the induced hom. -/
def baseChange (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N') :
    M.Hom M' :=
  hu.lift (u'.precomp a)

lemma baseChange_apply (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N')
    (p : X.pt) (x : N (f p)) :
    hu.baseChange u' a p (u p x) = u' p (a (f p) x) :=
  hu.lift_apply _ p x

lemma baseChange_rawMap (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N')
    (s : N.Raw) :
    (hu.baseChange u' a).rawMap (u.rawMap s) = u'.rawMap (a.rawMap s) :=
  hu.lift_rawMap (u'.precomp a) s

lemma baseChange_id (hu : u.IsBC) :
    hu.baseChange u (Hom.id N) = Hom.id M :=
  hu.ext_hom (hu.baseChange_apply u (Hom.id N))

lemma baseChange_comp (hu : u.IsBC) {u' : Map φ N' M'} (hu' : u'.IsBC)
    {N'' : ModSh S} {M'' : ModSh R} (u'' : Map φ N'' M'')
    (b : N'.Hom N'') (a : N.Hom N') :
    hu.baseChange u'' (b.comp a) = (hu'.baseChange u'' b).comp (hu.baseChange u' a) :=
  hu.ext_hom (by simp [baseChange_apply])

section

variable {W : Site} {D : RingSh W} {L : ModSh D}
  {k : Geom W Z} {h : Geom X W} {σ : RingSh.Map k T D} {τ : RingSh.Map h D R}

/-- Base change a semilinear map through a commutative square.

The situation is:
`P` on Z is pulled (along g : Y → Z) to `N` on Y via `v`.
`L` on W is pulled (along h : X → W) to `M` on X via `z`.
Given any map `a` from `P` to `L` over k : W → Z, we get its lift
from `N` to `M` over f : X → Y if g f = k h.

As with `baseChange`, we don't have to know the pullback property of z.
-/
def baseChangeMap (hv : v.IsBC) (z : Map τ L M) (φ : RingSh.Map f S R)
    (a : Map σ P L) (e : g.comp f = k.comp h)
    (he : ∀ s, φ.rawMap (ψ.rawMap s) = τ.rawMap (σ.rawMap s)) : Map φ N M :=
  hv.liftMap φ (z.compAs a (φ.comp ψ) e.symm he)

variable (hv : v.IsBC) (z : Map τ L M) (a : Map σ P L)
  (e : g.comp f = k.comp h)
  (he : ∀ s, φ.rawMap (ψ.rawMap s) = τ.rawMap (σ.rawMap s))

lemma baseChangeMap_rawMap (s : P.Raw) :
    (hv.baseChangeMap z φ a e he).rawMap (v.rawMap s) = z.rawMap (a.rawMap s) := by
  erw [baseChangeMap, liftMap_rawMap, compAs_rawMap_apply]

set_option backward.isDefEq.respectTransparency false in
lemma baseChangeMap_iff :
    (hv.baseChangeMap z φ a e he).IsBC ↔ (z.comp a).IsBC := by
  rw [baseChangeMap, liftMap_iff, compAs, isBC_castBase]

lemma baseChangeMap_apply (p : X.pt) (q : Y.pt) (r : W.pt) (t : Z.pt)
    (e₁ : f p = q) (e₂ : g q = t) (e₃ : h p = r) (e₄ : k r = t) (x : P t) :
    (hv.baseChangeMap z φ a e he).stalk' p q e₁ (v.stalk' q t e₂ x) =
      z.stalk' p r e₃ (a.stalk' r t e₄ x) := by
  rw [← comp_stalk'_apply, ← comp_stalk'_apply]
  exact stalk'_eq_of_rawMap _ _ (hv.baseChangeMap_rawMap z a e he) _ _ _ _ _

end

end IsBC

end OAI.NumberTheory.Transcendence.ModSh.Map
