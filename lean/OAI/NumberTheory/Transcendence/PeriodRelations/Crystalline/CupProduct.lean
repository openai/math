module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.DerivedLimit
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodFlip
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAction

/-!
# Multiplicative complexes and limits

For scalars and multiplicative naturality, use an auxiliary bundled complex
`Cup`. In particular for derived sections of sheaves of CDGAs, and for derived
limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open Cx
universe u v w

/-- Differential graded algebra. -/
structure Cup (R : Type*) [CommRing R] where
  cx : Cx.{u}
  [scalar : cx.Scalar R]
  one : cx.E 0
  prod : cx.Pairing cx cx
  dga : prod.DGA one
  bilinear : prod.Bilinear R

attribute [instance] Cup.scalar

namespace Cup

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {A : Cup R} {B : Cup S} {C : Cup T}
variable {σ : R →+* S} {τ : S →+* T}

structure Maps (A : Cup R) (B : Cup S) (σ : R →+* S) (f : A.cx ⟶ₖ B.cx) : Prop where
  semi : f.Semilinear σ
  one : f.f 0 A.one = B.one
  prod : A.prod.Maps B.prod f f f

lemma maps_id (A : Cup R) : A.Maps A (.id _) (.id _) :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩

lemma Maps.comp {f : A.cx ⟶ₖ B.cx} {g : B.cx ⟶ₖ C.cx}
    (hg : B.Maps C τ g) (hf : A.Maps B σ f) :
    A.Maps C (τ.comp σ) (g.comp f) where
  semi i r x := by simp [hf.semi.map_smul, hg.semi.map_smul]
  one := by simp [hf.one, hg.one]
  prod := hg.prod.comp hf.prod

/-- Restrict coefficients along a ring map. -/
def along (B : Cup S) (σ : R →+* S) : Cup R where
  cx := B.cx
  scalar := B.cx.compHom σ
  one := B.one
  prod := B.prod
  dga := B.dga
  bilinear :=
    letI := B.cx.compHom σ
    ⟨fun _ _ _ e r x y => B.bilinear.left e (σ r) x y,
      fun _ _ _ e r x y => B.bilinear.right e (σ r) x y⟩

lemma maps_along (B : Cup S) (σ : R →+* S) :
    (B.along σ).Maps B σ (.id _) :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩

lemma Maps.along {R' S' : Type*} [CommRing R'] [CommRing S']
    {f : A.cx ⟶ₖ B.cx} (hf : A.Maps B σ f)
    {a : R' →+* R} {b : S' →+* S} {σ' : R' →+* S'}
    (w : ∀ r, σ (a r) = b (σ' r)) :
    (A.along a).Maps (B.along b) σ' f :=
  ⟨fun i r x => by simpa only [w] using! hf.semi i (a r) x, hf.one, hf.prod⟩

variable {i j k : ℤ}

abbrev hone (A : Cup R) : A.cx.H 0 := A.cx.cl A.one

lemma Maps.hone {f : A.cx ⟶ₖ B.cx} (hf : A.Maps B σ f) :
    f.H 0 A.hone = B.hone := by
  rw [Cup.hone, Cup.hone, f.H_cl A.dga.cycle_one, hf.one]

def Comm (A : Cup R) : Prop :=
  ∀ ⦃i j k : ℤ⦄ (e : i+j = k) (x y),
    A.prod.H e x y = sign (i*j) • A.prod.H (by omega) y x

/-! ## Hypercohomology -/

section

attribute [local irreducible] CxSh.god

variable {X : Site} {Y : Site} {M : CDGASh X} {N : CDGASh Y}

/-- Derived sections, bundled. -/
def rg (c : M.ConstMap R) : Cup R :=
  letI := c.scalar
  ⟨M.cx.Rsections, M.cx.intoRsections.f 0 M.one, M.cup.rg, M.cup_DGA.rg, c.cup_bilinear.rg⟩

lemma maps_rg {c : M.ConstMap R} {d : N.ConstMap S} {u : M.Arrow N}
    (h : c.Maps d σ u) :
    (rg c).Maps (rg d) σ u.cx.rg := by
  let _ := c.scalar
  let _ := d.scalar
  refine ⟨h.semilinear.rg, ?_, u.cup.rg⟩
  change (u.cx.rg.comp M.cx.intoRsections).f 0 M.one = N.cx.intoRsections.f 0 N.one
  rw [← CxSh.Arrow.intoRsections, Hom.comp_f, AddMonoidHom.comp_apply, u.cx_one]

def adjust {X : Cx} {p q r : X.Pairing X X} (h : q = p)
    (s : p.Homotopy r) : q.Homotopy r := h.symm ▸ s

lemma maps_adjust {X : Cx} {Y : Cx}
    {p q r : X.Pairing X X} {p' q' r' : Y.Pairing Y Y}
    {h : q = p} {h' : q' = p'} {s : p.Homotopy r} {s' : p'.Homotopy r'}
    {f : X ⟶ₖ Y} (m : s.Maps s' f f f) :
    (adjust h s).Maps (adjust h' s') f f f := by cases h; cases h'; exact m

def rgFlip (M : CDGASh X) : M.cup.rg.Homotopy M.cup.rg.flip :=
  adjust (congrArg CxSh.Pairing.rg M.cup_flip.symm) (M.cup.flipHomotopy _)

lemma maps_rgFlip (u : M.Arrow N) :
    (rgFlip M).Maps (rgFlip N) u.cx.rg u.cx.rg u.cx.rg :=
  maps_adjust u.cup.flipHomotopy_rg

end

/-! ## Towers -/

/-- Inverse sequence of cup complexes. -/
structure Seq (R : Type*) [CommRing R] where
  slot : ℕ → Cup.{u} R
  step (n : ℕ) : (slot (n+1)).cx ⟶ₖ (slot n).cx
  maps (n) : (slot (n+1)).Maps (slot n) (.id _) (step n)

namespace Seq

variable (A : Seq R)

def inv : Inverse :=
  ⟨fun n => (A.slot n).cx, A.step⟩

instance (n) : (A.inv.slot n).Scalar R := (A.slot n).scalar

instance : A.inv.Linear R where
  step_linear n := (A.maps n).semi

def pair : A.inv.Pair A.inv A.inv :=
  ⟨fun n => (A.slot n).prod, fun n => (A.maps n).prod⟩

/-- Derived limit, bundled. -/
def limit : Cup R :=
  ⟨A.inv.total, A.inv.make (fun n => (A.slot n).one) 0, A.pair.total,
    A.pair.dga _ (fun n => (A.maps n).one) (fun n => (A.slot n).dga),
    A.pair.bilinear (fun n => (A.slot n).bilinear)⟩

def proj (n : ℕ) : A.limit.cx ⟶ₖ (A.slot n).cx := A.inv.proj n

lemma maps_proj (n) : A.limit.Maps (A.slot n) (.id _) (A.proj n) :=
  ⟨A.inv.proj_linear n, rfl, A.pair.maps_proj n⟩

def map (B : Seq S) (f : A.inv.Hom B.inv) : A.limit.cx ⟶ₖ B.limit.cx := f.total

lemma maps_map (B : Seq S) (f : A.inv.Hom B.inv)
    (h : ∀ n, (A.slot n).Maps (B.slot n) σ (f.app n)) :
    A.limit.Maps B.limit σ (A.map B f) where
  semi := f.semilinear (fun n => (h n).semi)
  prod := A.pair.maps_total B.pair (f := f) (g := f) (h := f) (fun n => (h n).prod)
  one := Inverse.eq (f.total.f _ A.limit.one) _
    (fun n => (h n).one)
    (fun n => map_zero ((f.app n).f _))

def lift {X : Cx} (f : Inverse.Cone X A.inv) : X ⟶ₖ A.limit.cx := f.total

lemma maps_lift (B : Seq S) (X : Cup R) (f : Inverse.Cone X.cx B.inv)
    (h : ∀ n, X.Maps (B.slot n) σ (f.app n)) :
    X.Maps B.limit σ (B.lift f) where
  semi := f.semilinear (fun n => (h n).semi)
  prod := B.pair.maps_cone _ (f := f) (g := f) (h := f) (fun n => (h n).prod)
  one := Inverse.eq (f.total.f _ X.one) _ (fun n => (h n).one) (fun _ => rfl)

lemma comm
    (s : ∀ n, (A.slot n).prod.Homotopy (A.slot n).prod.flip)
    (hs : ∀ n, (s (n+1)).Maps (s n) (A.step n) (A.step n) (A.step n)) :
    A.limit.Comm :=
  fun _ _ _ => A.pair.comm s hs

end Seq
end Cup

/-! ## Tower of sheaves -/

/-- Inverse system of sites and CDGA coefficients. -/
structure Layer (R : Type*) [CommRing R] where
  site : ℕ → Site.{u}
  sh (n : ℕ) : CDGASh.{u,v} (site n)
  scal (n : ℕ) : (sh n).ConstMap R
  step (n : ℕ) : (sh (n+1)).Arrow (sh n)
  compat (n) : (scal (n+1)).Maps (scal n) (.id _) (step n)

namespace Layer

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def seq (M : Layer R) : Cup.Seq R where
  slot n := Cup.rg (M.scal n)
  step n := (M.step n).cx.rg
  maps n := Cup.maps_rg (M.compat n)

def value (M : Layer R) : Cup R := M.seq.limit

lemma comm (M : Layer R) : M.value.Comm :=
  M.seq.comm (fun n => Cup.rgFlip (M.sh n)) (fun n => Cup.maps_rgFlip (M.step n))

structure Arrow (M : Layer R) (N : Layer S) (σ : R →+* S) where
  app (n : ℕ) : (M.sh n).Arrow (N.sh n)
  comm (n) : (N.step n).comp (app (n+1)) = (app n).comp (M.step n)
  compat (n) : (M.scal n).Maps (N.scal n) σ (app n)

namespace Arrow

lemma rg_comp {X : Site} {Y : Site} {Z : Site}
    {A : CDGASh X} {B : CDGASh Y} {C : CDGASh Z}
    (g : B.Arrow C) (f : A.Arrow B) :
    (g.comp f).cx.rg = g.cx.rg.comp f.cx.rg := by
  rw [CDGASh.Arrow.comp_cx, CxSh.Arrow.rg_comp]

variable {M : Layer R} {N : Layer S} {P : Layer T}
variable {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}

def inv (f : Arrow M N σ) : M.seq.inv.Hom N.seq.inv where
  app n := (f.app n).cx.rg
  comm n := by
    exact (rg_comp (N.step n) _).symm.trans
      ((congrArg (fun u => u.cx.rg) (f.comm n)).trans (rg_comp _ _))

def map (f : Arrow M N σ) : M.value.cx ⟶ₖ N.value.cx := M.seq.map N.seq f.inv

lemma maps (f : Arrow M N σ) : M.value.Maps N.value σ f.map :=
  M.seq.maps_map _ _ (fun n => Cup.maps_rg (f.compat n))

lemma qiso (f : Arrow M N σ)
    (h : ∀ n, (f.app n).cx.rg.Qiso) : f.map.Qiso :=
  f.inv.qiso h

lemma congr {σ' : R →+* S} {f : Arrow M N σ} {g : Arrow M N σ'}
    (e : ∀ n, f.app n = g.app n) : f.map = g.map :=
  congrArg Inverse.Hom.total (show f.inv = g.inv from Inverse.Hom.ext <|
    funext fun n => congrArg (fun u => u.cx.rg) (e n))

lemma eq_id {σ : R →+* R} {f : Arrow M M σ}
    (e : ∀ n, f.app n = .id _) : f.map = .id _ := by
  suffices f.inv = M.seq.inv.homId from congrArg Inverse.Hom.total this
  refine Inverse.Hom.ext (funext fun n => ?_)
  suffices (f.app n).cx.rg = .id _ from this
  rw [e, CDGASh.Arrow.id_cx, CxSh.Arrow.rg_id]

lemma comp_eq {f : Arrow M N σ} {g : Arrow N P τ} {h : Arrow M P ρ}
    (e : ∀ n, (g.app n).comp (f.app n) = h.app n) :
    g.map.comp f.map = h.map :=
  Inverse.total_comp_eq (f := f.inv) (g := g.inv) (h := h.inv)
    (fun n => (rg_comp _ _).symm.trans (congrArg (fun u => u.cx.rg) (e n)))

lemma square {S' : Type*} [CommRing S'] {N' : Layer S'} {σ' : R →+* S'} {τ' : S' →+* T}
    {f : Arrow M N σ} {g : Arrow N P τ} {f' : Arrow M N' σ'} {g' : Arrow N' P τ'}
    (e : ∀ n, (g.app n).comp (f.app n) = (g'.app n).comp (f'.app n)) :
    g.map.comp f.map = g'.map.comp f'.map :=
  Inverse.total_square (f := f.inv) (g := g.inv) (f' := f'.inv) (g' := g'.inv)
    (fun n => (rg_comp _ _).symm.trans
      ((congrArg (fun u => u.cx.rg) (e n)).trans (rg_comp _ _)))

end Arrow
end Layer

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
