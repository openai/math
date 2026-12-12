module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathContinuity

/-!
# Tagged torsors

Proxy finite transports by torsors of frames. Adapted especially from
OAI.NumberTheory.Transcendence.IteratedPeriods.Signs and OAI.NumberTheory.Transcendence.PeriodRelations.Mark.Equivariant (`model_right`).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace EtalePathAction

variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {x : R →+* ℂ}

public theorem realize {I : Type*} [Finite I] (act : Line x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x A), ∀ (p : Line x x) i, sol p (e i) = e (act p i) := by
  obtain ⟨A,_,_,_,_,e,he⟩ := EtSite.realize act hc
  exact ⟨A,_,_,inferInstance,inferInstance,e.trans (read x),
    fun p i => congrArg (read x) (he p i)⟩

variable {A B : Type}
  [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
  [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]

public theorem full (f : Sol x B → Sol x A)
    (h : ∀ (p : Line x x) s, sol p (f s) = f (sol p s)) :
    ∃ g : A →ₐ[R] B, ∀ s, s.comp g = f s := by
  obtain ⟨g,hg⟩ := EtSite.full (fun s => (read x).symm (f (read x s)))
    fun p s => congrArg (read x).symm (h p (read x s))
  exact ⟨g, fun s => congrArg (read x) (hg ((read x).symm s))⟩

public theorem full_iso (f : Sol x B ≃ Sol x A)
    (h : ∀ (p : Line x x) s, sol p (f s) = f (sol p s)) :
    ∃ g : A ≃ₐ[R] B, ∀ s, s.comp g.toAlgHom = f s := by
  obtain ⟨g,hg⟩ := EtSite.full_iso (((read x).trans f).trans (read x).symm)
    fun p s => congrArg (read x).symm (h p (read x s))
  exact ⟨g, fun s => congrArg (read x) (hg ((read x).symm s))⟩

public theorem faithful (f g : A →ₐ[R] B)
    (h : ∀ s : Sol x B, s.comp f = s.comp g) : f = g :=
  EtSite.faithful _ _ fun s => congrArg (read x).symm (h (read x s))

end EtalePathAction

variable {H : Hall}

@[expose] public section

namespace Hall

abbrev Fiber (H : Hall) (s : H.Mark) (A : Type) [CommRing A] [Algebra H.A A] :=
  Sol (H.loc s).toRingHom A

variable {A : Type} [CommRing A] [Algebra H.A A] [Algebra.Etale H.A A] [Module.Finite H.A A]

def thread (H : Hall) (s : H.Mark) {A : Type} [CommRing A] [Algebra H.A A]
    [Algebra.Etale H.A A] [Module.Finite H.A A] :
    H.Fiber H.zero A ≃ H.Fiber s A := (H.rope s).sol

lemma thread_zero (b : H.Fiber H.zero A) : H.thread H.zero b = b := by
  rw [thread, rope_zero]
  exact DFunLike.congr_fun EtalePathAction.sol_refl b

lemma Route.sol_square {x y z w : H.Pt}
    {p : H.Route x y} {q : H.Route y w} {r : H.Route x z} {t : H.Route z w}
    (e : p.trans q = r.trans t)
    (b : Sol x.toRingHom A) :
    q.sol (p.sol b) = t.sol (r.sol b) :=
  (DFunLike.congr_fun (Route.sol_trans p q) b).symm.trans
    ((congrArg (fun v : H.Route x w => v.sol b) e).trans (DFunLike.congr_fun (Route.sol_trans r t) b))

lemma rope_moor (s t) (p : H.Route (H.loc s) (H.loc t)) :
    (H.rope s).trans p = (H.moor s t p).trans (H.rope t) := by
  unfold moor
  exact ((Site.FPath.trans_assoc ((H.rope s).trans p) (H.rope t).symm (H.rope t)).trans
    ((congrArg ((H.rope s).trans p).trans (Site.FPath.symm_trans (H.rope t))).trans
     (Site.FPath.trans_refl _))).symm

lemma thread_transport (s t) (p : H.Route (H.loc s) (H.loc t))
    (b : H.Fiber H.zero A) :
    p.sol (H.thread s b) = H.thread t (Hall.Route.sol (H.moor s t p) b) := by
  exact Route.sol_square (rope_moor s t p) b

lemma thread_cont (b : H.Fiber H.zero A) (a : A) :
    Continuous (fun s => H.thread s b a) :=
  sail_continuous H.loc (fun s => H.thread s b) (fun s t p => by
    rw [thread_transport, moor_sail]
    exact congrArg _ (DFunLike.congr_fun EtalePathAction.sol_refl b)) a

end Hall
end

variable {G G' : Type} [Group G] [Group G']

/-- Torsor realizing an action. -/
public structure Tagged (act : H.Anchor →* G) where
  T : Torsor H.A G
  e : G ≃ H.Fiber H.zero T
  move (p : H.Anchor) (g : G) : Hall.Route.sol p (e g) = e (act p * g)
  right (g h : G) : (e g).comp (T.act h).toAlgHom = e (g*h)

namespace Tagged
variable {act : H.Anchor →* G} {act' : H.Anchor →* G'}

public theorem nonempty [Finite G] (hc : IsLocallyConstant act) :
    Nonempty (Tagged act) := by
  let x := (H.loc H.zero).toRingHom
  obtain ⟨A,_,_,_,_,e,he⟩ := EtalePathAction.realize ((MulAction.toPermHom G G).comp act)
    (hc.comp (MulAction.toPermHom G G))
  change ∀ (p : H.Anchor) g, EtalePathAction.sol p (e g) = e (act p * g) at he
  choose f hf using fun g : G =>
    EtalePathAction.full_iso ((e.symm.trans (Equiv.mulRight g)).trans e) (fun p s => by
      obtain ⟨i,rfl⟩ := e.surjective s
      simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.symm_apply_apply]
      erw [he, he, Equiv.symm_apply_apply, mul_assoc])
  have right (g h) : (e g).comp (f h).toAlgHom = e (g*h) := by rw [hf]; simp
  have fiber (y : H.A →+* ℂ) :
      ∃ e' : G ≃ Sol y A, ∀ g h, (e' g).comp (f h).toAlgHom = e' (g*h) := by
    obtain ⟨p⟩ : Nonempty (EtalePathAction.Line x y) := EtSite.path_nonempty ..
    refine ⟨e.trans (EtalePathAction.sol p), fun g h => ?_⟩
    rw [Equiv.trans_apply, Equiv.trans_apply, ← right, EtalePathAction.sol_comp]

  have ext (a b : A ≃ₐ[H.A] A)
      (h : ∀ g, (e g).comp a.toAlgHom = (e g).comp b.toAlgHom) :
      a = b := by
    have h' := EtalePathAction.faithful (x := x) a.toAlgHom b.toAlgHom fun s => by
      obtain ⟨g,rfl⟩ := e.surjective s
      exact h g
    have hv := DFunLike.congr_fun h'
    exact AlgEquiv.ext hv
  let actA : G →* (A ≃ₐ[H.A] A) :=
    ⟨⟨f, ext _ _ fun g => by rw [right, mul_one]; rfl⟩, fun g h =>
      ext _ _ fun k => by
        change _ = ((e k).comp (f g).toAlgHom).comp (f h).toAlgHom
        rw [right,right,right,mul_assoc]⟩
  let T : Torsor H.A G :=
    { A, act := actA
      nonempty := fun y => ⟨(fiber y).choose 1⟩
      unique := fun y u v => by
        obtain ⟨e',he'⟩ := fiber y
        obtain ⟨g,rfl⟩ := e'.surjective u
        obtain ⟨h,rfl⟩ := e'.surjective v
        change ∃! j, (e' g).comp (f j⁻¹).toAlgHom = e' h
        simp_rw [he', EmbeddingLike.apply_eq_iff_eq]
        exact ⟨h⁻¹ * g, by group, fun j hj => by rw [← hj]; group⟩ }
  exact ⟨⟨T,e,he,right⟩⟩

variable (x : Tagged act) (y : Tagged act')

public theorem map (u : G →* G') (hu : ∀ p, u (act p) = act' p) :
    ∃ f : TorsorMap u x.T y.T, ∀ g, (x.e g).comp f.ψ = y.e (u g) := by
  obtain ⟨f,hf⟩ := EtalePathAction.full (fun s => y.e (u (x.e.symm s))) fun p s => by
    obtain ⟨g,rfl⟩ := x.e.surjective s
    erw [Equiv.symm_apply_apply, show EtalePathAction.sol p (x.e g) = _ from x.move p g,
      Equiv.symm_apply_apply, map_mul, hu]
    exact y.move _ _
  have h (g) : (x.e g).comp f = y.e (u g) := by rw [hf, Equiv.symm_apply_apply]
  refine ⟨⟨f,?_⟩, h⟩
  intro g
  apply DFunLike.congr_fun (show (x.T.act g).toAlgHom.comp f =
    f.comp (y.T.act (u g)).toAlgHom from ?_)
  apply EtalePathAction.faithful (x := (H.loc H.zero).toRingHom)
  intro s
  obtain ⟨k,rfl⟩ := x.e.surjective s
  change ((x.e k).comp (x.T.act g).toAlgHom).comp f =
    ((x.e k).comp f).comp (y.T.act (u g)).toAlgHom
  rw [right, h, h, map_mul, right]

public section
def frame (s : H.Mark) : H.Fiber s x.T := H.thread s (x.e 1)

lemma frame_cont (a : x.T) : Continuous (fun s => x.frame s a) :=
  Hall.thread_cont _ _

lemma frame_transport (s t : H.Mark) (p : H.Route (H.loc s) (H.loc t)) :
    x.T.pushSol (act (H.moor s t p)) (p.sol (x.frame s)) = x.frame t := by
  unfold frame Torsor.pushSol
  rw [Hall.thread_transport, move, mul_one]
  unfold Hall.thread Hall.Route.sol
  erw [← EtalePathAction.sol_comp, right, mul_inv_cancel]

lemma frame_map {u : G →* G'} (f : TorsorMap u x.T y.T)
    (hf : ∀ g, (x.e g).comp f.ψ = y.e (u g)) (s : H.Mark) :
    (x.frame s).comp f.ψ = y.frame s := by
  unfold frame Hall.thread Hall.Route.sol
  erw [← EtalePathAction.sol_comp, hf, map_one]
end
end Tagged

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
