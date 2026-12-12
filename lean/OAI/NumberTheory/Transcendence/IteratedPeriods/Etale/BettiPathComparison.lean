module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.LocalSystems
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# Analytic path comparison for étale cohomology

Classes represented on étale charts agree with Betti transport along
analytic paths. The criterion for locally constant sheaves then gives
the corresponding étale local system and its path comparison.
-/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Cell Curves Arch
open PeriodRelations.Adelic.Relative.EtaleTransport

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

variable [ArtinKit]
variable {S : Scheme.{0}} (r : S ⟶ Sp ℚ) [Smooth r]
variable {A : Cell (SFT S)} (solid : BettiStiff A)
variable {m : ℕ} {i : ℤ}

include r in
lemma compare_chart_along_path {U : S.EtChart} [IsAffine U.left]
    (v : (A.bch U.hom).Het (ZMod m) i)
    {T : Type} [TopologicalSpace T] (e : C(T, S.pt ℂ))
    (l : ∀ t, (toGeomPt (e t)).Lift U.hom)
    (hl : Continuous (fun t => (⟨(l t).hom⟩ : U.left.pt ℂ)))
    (x y) (p : πpath x y) :
    solid.tr (ZMod m) i (p.map e) (A.relEB (ZMod m) i _ (chartHet U v _ (l x))) =
      A.relEB (ZMod m) i _ (chartHet U v _ (l y)) := by
  let d : C(T,U.left.pt ℂ) := ⟨_,hl⟩
  have hd t : U.hom.pt (d t) = e t := Scheme.pt.ext (l t).fac
  have : IsSFT (U.hom ≫ r) := {}
  obtain ⟨b,hb⟩ := exists_probe_EB (U.hom ≫ r) d (Sp.pt (algebraMap ℚ ℂ))
    (fun _ => Function.LeftInverse.injective Sp.pt_toRingHom (Subsingleton.elim ..)) v
  obtain ⟨b,rfl⟩ := ((A.isCart_bc _).bijective_probePull (ZMod m) i hd).surjective b

  have eq (t) :
      A.relEB (ZMod m) i _ (chartHet U v _ (l t)) =
        A.evB (ZMod m) i e t rfl b := by
    apply ((A.isCart_bc _).bijective_pullB (ZMod m) i (hd t)).injective
    exact ((A.isCart_bc _).relEB_germ (l t) (pt_idC (d t)) (hd t) v).trans
      ((hb t).symm.trans ((A.bc _).evB_probePull (ZMod m) i hd t rfl rfl (hd t) b))
  erw [eq x, eq y]
  exact solid.tr_map_ev (ZMod m) i e p b

include r in
lemma exists_lisse_bettiTransport (h : FiberGerms A) (m : ℕ) [NeZero m] (i : ℤ) :
    ∃ k : (h.sheets m i).Lisse, ∀ (x y : S.pt ℂ) (p : πpath x y) v,
      A.relEB (ZMod m) i y ((path (.id _) p).tr k v) =
        solid.tr (ZMod m) i p (A.relEB (ZMod m) i x v) := by
  let e x := Equiv.ofBijective (A.relEB (ZMod m) i x) (bijective_relEB i m x)
  let tr {x y} (p : πpath x y) :=
    (e x).trans ((solid.tr (ZMod m) i p).toEquiv.trans (e y).symm)
  have eq x y (p : πpath x y) v :
      e y (tr p v) = solid.tr (ZMod m) i p (e x v) :=
    (e y).apply_symm_apply _
  have : Nonempty (ℚ →+* ℂ) := ⟨algebraMap ..⟩
  have track : Tracks tr (h.sheets m i) := by
    refine ⟨?_,?_,?_⟩
    · intro x y z p q
      refine Equiv.ext fun v => (e z).injective ?_
      rw [Equiv.trans_apply (tr p) (tr q), eq, eq, eq]
      exact Stiff.tr_trans_apply ..
    · intro x
      have : Finite (A.HB x (ZMod m) i) := Module.finite_of_finite (ZMod m)
      exact Finite.of_injective _ (e x).injective
    · intro x v
      obtain ⟨U,t,a,rfl⟩ := h.through m i v
      obtain ⟨V,_,_,s,j,rfl⟩ := refinePt r U t
      refine ⟨V,s,_,h.chart_good m i V _,?_,FiberGerms.chart_res m i j a x s⟩
      intro T _ g l hl x y p
      exact (e _).injective ((eq ..).trans (compare_chart_along_path r solid _ g l hl x y p))
  refine ⟨track.lisse r, fun x y p v => ?_⟩
  rw [track.walk r]
  exact eq ..

include r solid in
public theorem compatibleCohomology_of_fiberGerms (h : FiberGerms A) : CompatibleCohomology A where
  toLisseCohomology := ⟨h, fun m _ i => (exists_lisse_bettiTransport r solid h m i).choose⟩
  solid := solid
  walk := @fun _ m _ i _ _ => (exists_lisse_bettiTransport r solid h m i).choose_spec _ _

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
