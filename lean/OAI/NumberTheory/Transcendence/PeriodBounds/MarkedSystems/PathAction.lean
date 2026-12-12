module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem

/-!
# Routes act on solutions of finite étale algebras

Just wrappers of EtGalois, EtFieldPath and OAI.NumberTheory.Transcendence.Curves.Paths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open AlgebraicGeometry EtSite

namespace EtalePathAction

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

abbrev Line (x y : R →+* ℂ) := OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath (Sp.pt x) (Sp.pt y)

abbrev seat (x : R →+* ℂ) := Arch.toGeomPt (Sp.pt x)

variable [Algebra R A]

def read (x : R →+* ℂ) : Sol (seat x).rv A ≃ Sol x A :=
  solCast (Sp.toRingHom_pt x)

variable [ConnectedSpace (PrimeSpectrum R)] [Algebra.Etale R A] [Module.Finite R A]
  {x y z : R →+* ℂ}

def sol (p : Line x y) : Sol x A ≃ Sol y A :=
  (read x).symm.trans (p.trSol.trans (read y))

lemma sol_read (p : Line x y) (s : Sol (seat x).rv A) :
    sol p (read x s) = read y (p.trSol s) := rfl

lemma locallyConstant_sol :
    IsLocallyConstant fun p : Line x y => sol (A := A) p :=
  Site.FPath.locallyConstant_trSol.comp fun e => (read x).symm.trans (e.trans (read y))

lemma sol_refl : sol (A := A) (.refl _ : Line x x) = Equiv.refl _ := by
  rw [sol, Site.FPath.trSol_refl]; rfl

lemma sol_trans (p : Line x y) (q : Line y z) :
    sol (A := A) (p.trans q) = (sol p).trans (sol q) := by
  refine Equiv.ext fun s => ?_
  obtain ⟨s,rfl⟩ := (read x).surjective s
  rw [Equiv.trans_apply, sol_read, sol_read, sol_read, Site.FPath.trSol_trans, Equiv.trans_apply]

lemma sol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (p : Line x y) (s : Sol x A) (f : B →ₐ[R] A) :
    sol p (s.comp f) = (sol p s).comp f :=
  congrArg (read y) (p.trSol_comp ((read x).symm s) f)

lemma sol_field (ι : EtEmbedding (seat x) (seat y)) (s : Sol x A) :
    (sol ι.path s).toRingHom = ι.hom.comp s.toRingHom :=
  DFunLike.ext _ _ (ι.path_trSol ((read x).symm s))

variable [ConnectedSpace (PrimeSpectrum S)] [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]

private lemma natural_aux (f : R →+* S)
    (g : Sol ((algebraMap S B).comp f) A)
    {x y : (Sp R).pt ℂ} {u v : (Sp S).pt ℂ}
    (eu : (Sp.map f).pt u = x)
    (ev : (Sp.map f).pt v = y)
    (p : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath u v)
    (a : Sol (Arch.toGeomPt x).rv A) (b : Sol (Arch.toGeomPt u).rv B)
    (h : a.toRingHom = b.toRingHom.comp g.toRingHom) :
    ((OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath _ eu ev p).trSol a).toRingHom =
      (p.trSol b).toRingHom.comp g.toRingHom := by
  subst x y
  have e : a = res g _ b := by
    have w := DFunLike.congr_fun h
    exact DFunLike.ext _ _ w
  rw [e]
  change (((spMap f).sendPath p).trSol (res g _ b)).toRingHom = _
  rw [Site.FPath.trSol_res]
  rfl

lemma natural (f : R →+* S)
    {u v : S →+* ℂ}
    (eu : (Sp.map f).pt (Sp.pt u) = Sp.pt x)
    (ev : (Sp.map f).pt (Sp.pt v) = Sp.pt y)
    (g : A →+* B)
    (h : g.comp (algebraMap R A) = (algebraMap S B).comp f)
    (p : Line u v) (a : Sol x A) (b : Sol u B)
    (e : a.toRingHom = b.toRingHom.comp g) :
    (sol (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath _ eu ev p) a).toRingHom =
      (sol p b).toRingHom.comp g :=
  natural_aux f ⟨g, DFunLike.congr_fun h⟩ eu ev p ((read x).symm a) ((read u).symm b) e

lemma self (p : Line x y) (a : Sol x R) :
    (sol p a).toRingHom = y :=
  DFunLike.ext _ _ (sol p a).commutes

end EtalePathAction

variable {H J : Hall}
variable {A : Type} [CommRing A] [Algebra H.A A] [Algebra.Etale H.A A] [Module.Finite H.A A]
variable {x y z : H.Pt}

abbrev Hall.Route.sol (p : H.Route x y) : Sol x.toRingHom A ≃ Sol y.toRingHom A :=
  EtalePathAction.sol p

lemma Hall.Route.locallyConstant_sol :
    IsLocallyConstant fun p : H.Route x y => p.sol (A := A) :=
  EtalePathAction.locallyConstant_sol

lemma Hall.sol_via (σ : ℂ →+* ℂ) (h : ∀ a, σ (x a) = y a)
    (s : Sol x.toRingHom A) :
    ((H.via σ h).sol s).toRingHom = σ.comp s.toRingHom :=
  EtalePathAction.sol_field (H.carrier σ h) s

lemma Hall.Route.sol_trans (p : H.Route x y) (q : H.Route y z) :
    Hall.Route.sol (A := A) (p.trans q) = p.sol.trans q.sol :=
  EtalePathAction.sol_trans p q

lemma Hom.sol_send (f : Hom J H)
    {u v : J.Pt}
    {B : Type} [CommRing B] [Algebra J.A B] [Algebra.Etale J.A B] [Module.Finite J.A B]
    (eu : f.pt u = x) (ev : f.pt v = y) (g : A →+* B)
    (h : g.comp (algebraMap H.A A) = (algebraMap J.A B).comp f.ψ)
    (p : J.Route u v)
    (a : Sol x.toRingHom A) (b : Sol u.toRingHom B)
    (e : a.toRingHom = b.toRingHom.comp g) :
    ((f.send eu ev p).sol a).toRingHom = (p.sol b).toRingHom.comp g :=
  EtalePathAction.natural _ (f.seatOfEq eu) (f.seatOfEq ev) g h p a b e

attribute [local instance] etaleAnFacts

/-- Archimedean transport in any family of points with a continuous lift. -/
lemma Hall.sol_sail {T : Type} [TopologicalSpace T] (g : C(T, H.Pt)) {u v : T}
    (p : Path.Homotopic.Quotient u v)
    (s : ∀ t, Sol (g t).toRingHom A)
    (h : ∀ a, Continuous (fun t => s t a)) :
    (H.sail (p.map g)).sol (s u) = s v := by
  unfold Hall.sail
  rw [Arch.path_map]
  exact congrArg (EtalePathAction.read _) (Arch.path_trSol (H.seat.comp g) p
    (fun t => (EtalePathAction.read _).symm (s t)) h)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
