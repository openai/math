module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Cost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.ViewGeometry
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Trace

/-!
# Positioning orders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

open CategoryTheory

variable {k l : Type} [Field k] [Field l] (e : Retag k l)
  {R S T : CommAlgCat.{0} k}


open HeckeLFunctions HeckeLFunctions.Lift

variable {D E : Display l} [IsSite D] [IsSite E] {U V : D.Patch} {P P' : Type}

def orders (L : Orders D P) : Orders (e.site D) P where
  S := L.S
  support := L.support
  patch s := (L.patch s).view (e.visit D)
  ideal s p := (L.ideal s p).view (e.visit D)

def setup (W : Setup D P) : Setup (e.site D) P where
  ord := e.orders W.ord
  family := e.family W.family

theorem setup_refl {D : Display k} [IsSite D] (W : Setup D P) :
    (refl k).setup W = W := rfl

local notation "v" => e.visit D

theorem view_image (I : Frac U) (h : V ≤ U) :
    (I.image h).view v = (I.view v).image (Display.Patch.view_mono _ h) :=
  Frac.view_sat _ (I.stable.rawImage h)

theorem view_restrict (I : Frac U) (F : DisplayMap E D) :
    (I.restrict F).view (e.visit E) = (I.view v).restrict (e.siteMap F) :=
  Frac.view_sat _ (I.stable.restrict F)

theorem view_one : (1 : Frac U).view v = 1 :=
  by rw [← Display.Eqn.frac_top, Frac.view_frac]; exact Display.Eqn.frac_top



variable (L : Orders D P)

theorem view_multiplies (I J : Frac U) (X x) :
    (I.view v).Multiplies (J.view v) X x ↔ I.Multiplies J ((e.visit D).obj X) x := by
  constructor
  · intro h Y
    obtain ⟨Y,rfl⟩ := (e.visit_reindex D).obj.surjective Y
    exact fun f => h (Y := Y) f
  · intro h Y f
    exact h ((e.visit D).map f)

private theorem denom_fwd (X x) (h : (e.orders L).Denom X x) :
    L.Denom ((e.visit D).obj X) x := by
  induction h with
  | @basic _ s h => exact .basic (s := s) h
  | mul _ _ h g => exact .mul h g
  | dvd h _ g => exact .dvd h g

private theorem denom_back (X x) (h : L.Denom ((e.visit D).obj X) x) :
    (e.orders L).Denom X x := by
  induction h with
  | @basic _ s h => exact .basic (s := s) h
  | mul _ _ h g => exact .mul h g
  | dvd h _ g => exact .dvd h g

theorem orders_denom (X) : (e.orders L).denom X = L.denom ((e.visit D).obj X) :=
  Submonoid.ext fun _ => ⟨denom_fwd _ _ _ _,denom_back _ _ _ _⟩

open Orders

section
variable [AddCommGroup P] [Lattice P]

theorem gates (h : L.Gates) : (e.orders L).Gates := by
  intro X s p hp p0
  obtain ⟨g,hg⟩ := h ((e.visit D).obj X) s p hp p0
  exact ⟨g,hg.fit,hg.mem,hg.small,hg.large⟩

variable [Module ℝ P]

theorem orders_law [L.Law] : (e.orders L).Law where
  zero_fits := Law.zero_fits (L := L)
  add_fits := Law.add_fits (L := L)
  smul_fits := Law.smul_fits (L := L)
  fits_abs_le := Law.fits_abs_le (L := L)
  patch_bot := congrArg (·.view v) (Law.patch_bot (L := L))
  patch_anti _ _ h := Display.Patch.view_mono _ (L.patch_anti h)
  ideal_add hp hq := (congrArg (·.view v) (Law.ideal_add (L := L) hp hq)).trans (Frac.view_mul ..)
  ideal_anti hp hq h := Frac.view_mono _ (Law.ideal_anti (L := L) hp hq h)
  enlarge h hp := by
    have g := congrArg (·.view v) (Law.enlarge (L := L) h hp)
    simp only [Frac.view_mul,view_image] at g
    exact g
  ordinary s := (Frac.view_mono _ (Law.ordinary (L := L) s)).trans (e.view_one).le
  full {s p X} := Law.full (L := L) (s := s) (p := p) (X := (e.visit D).obj X)

theorem setup_good (W : Setup D P) [W.Good] : (e.setup W).Good where
  law := e.orders_law _
  gates := e.gates _ Setup.Good.gates
  exact := e.family_exact Setup.Good.exact
  denom X := (Setup.Good.denom (U := W) ((e.visit D).obj X)).trans (e.orders_denom _ _).symm

end

section
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
  {F : DisplayMap E D} {φ : P →ₗ[ℝ] P'}

theorem orders_transports {L' : Orders E P'} {s t} (h : L.Transports L' F φ s t) :
    (e.orders L).Transports (e.orders L') (e.siteMap F) φ s t where
  fit := h.fit
  patch := Display.Patch.view_mono _ h.patch
  ideal hp := by
    have g := congrArg (·.view (e.visit E)) (h.ideal hp)
    simp only [Frac.view_mul,view_image,view_restrict] at g
    exact g

theorem setup_compare [Lattice P] [Lattice P']
    {W : Setup D P} {W' : Setup E P'} (h : W.Compare W' F φ) :
    (e.setup W).Compare (e.setup W') (e.siteMap F) φ where
  mapping := e.family_mapping h.mapping
  ord := {
    mono := h.ord.mono
    transports := fun s => (h.ord.transports s).imp (fun _ => e.orders_transports _) }

end

/-- Regular-section ring under positioning (maps both ways identity). -/
def regIso (s) (X) :
    e.al ((e.orders L).O s X) ≅ L.O s ((e.visit D).obj X) where
  hom := under (.id _) (e.via ((e.orders L).inc s X)) (L.inc s ((e.visit D).obj X))
    (fun _ => rfl)
  inv := under (.id _) (L.inc s ((e.visit D).obj X)) (e.via ((e.orders L).inc s X))
    (fun _ => rfl)
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem evalO_val (f : R ⟶ S) {U} (h : Reg.Lands f U) (x : Reg.O U) :
    algebraMap S (Reg (⊤ : SpecOpen S)) (Reg.evalO f h x) =
      Reg.map f.hom.toRingHom h (Reg.val x) := by
  have eq : Reg.evalO f h ≫ Reg.inc ⊤ = Reg.pullO f h := by
    simp [Reg.evalO]
  exact congrArg (fun g => Reg.val (g x)) eq

variable (W : Setup D P) (s : W.ord.S) (X : (e.site D).Test)

local notation "Y" => View.obj (e.visit D) X

theorem setup_access : (e.setup W).Access s X ↔ W.Access s Y := Iff.rfl

theorem setup_eval (h : W.Access s Y) :
    e.via ((e.setup W).eval (X := X) h) ≫ (e.merIso (W.dec Y)).hom =
      (e.regIso W.ord s X).hom ≫ W.eval h := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => Reg.top_bijective.injective ?_)
  exact (evalO_val ((e.setup W).dec X).mer h x).trans
    (evalO_val (W.dec Y).mer h x).symm

def ordTropic : Trop k ((e.setup W).ord.O s X) ≃ₗ[ℚ] Trop l (W.ord.O s Y) :=
  e.tropicAt (e.regIso W.ord s X)

theorem merTropic_eval (h : (e.setup W).Access s X) (b) :
    e.merTropic (W.dec Y) (Trop.map ((e.setup W).eval h).hom b) =
      Trop.map (W.eval (X := Y) h).hom (e.ordTropic W s X b) :=
  e.tropicAt_map (e.setup_eval W s X h) b

private theorem ordTropic_prin (u : ((e.setup W).ord.O s X)ˣ) :
    e.ordTropic W s X (Trop.prin k u) = Trop.prin (R := W.ord.O s Y) l u := by
  erw [ordTropic,tropicAt_apply,tropic_prin,Trop.map_prin]
  rfl

variable [AddCommGroup P]

private theorem setup_bound (p x) :
    (e.setup W).ord.Bound s p X x ↔ W.ord.Bound s p Y x := by
  have m := e.view_multiplies (W.ord.M s) (W.ord.ideal s p) X (Reg.val x)
  exact ⟨fun h => ⟨h.fit,m.mp h.mult⟩, fun h => ⟨h.fit,m.mpr h.mult⟩⟩

variable [Module ℝ P]

private theorem setup_test (N p c u) :
    (e.setup W).ord.Test s X N p c u ↔ W.ord.Test s Y N p c u :=
  ⟨fun h => ⟨h.fit,h.fit_err,(setup_bound ..).mp h.pos,(setup_bound ..).mp h.neg⟩,
   fun h => ⟨h.fit,h.fit_err,(setup_bound ..).mpr h.pos,(setup_bound ..).mpr h.neg⟩⟩

theorem setup_trace (p c b) :
    (e.setup W).ord.Trace s X p c b ↔
    W.ord.Trace s Y p c (e.ordTropic W s X b) := by
  constructor
  · rintro ⟨N,hN,u,hu,he⟩
    refine ⟨N,hN,u,(setup_test ..).mp hu, ?_⟩
    rw [← map_nsmul,he,ordTropic_prin]
  · rintro ⟨N,hN,u,hu,he⟩
    refine ⟨N,hN,u,(setup_test ..).mpr hu,(e.ordTropic W s X).injective ?_⟩
    erw [map_nsmul,ordTropic_prin,he]

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
