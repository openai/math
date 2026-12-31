module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Seal

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CoreCase
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
For two badges over a V-closed ring, orbit-equivalence at the generic point extends. At sufficiently high level the generic equivalence lifts to full level; the associated poles agree after translating by a constant; bounded pole loci are separated.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Badge
open Shape
variable {R : Roster} {S : Shape R} {A : R.Alg}

def ConstantJ (R : Roster) : Prop :=
  ∀ (A : R.Alg) [IsDomain A] [PerfectRing A R.p],
    Function.Surjective ⇑(J.map (p:=R.p) (n:=R.n) (σ:=R.σ) (algebraMap R.k A))

lemma allKin (kin : ConstantJ R) [IsDomain A] [PerfectRing A R.p]
    {b c : Badge S A} (e : b.data = c.data) : ∃ j : R.JAll, j • b = c := by
  have h (i) : R.ratF _ (c.g i * (b.g i)⁻¹) = c.g i * (b.g i)⁻¹ := by
    rw [map_mul,map_inv]
    symm
    nth_rw 1 [show c.g i = _ from c.mark i]
    nth_rw 1 [show b.g i = _ from b.mark i]
    rw [e]; group
  choose j hj using fun i => kin A (J.mk _ (h i))
  refine ⟨j,Badge.ext e ?_⟩
  funext i
  rw [smul_g]
  have u : R.ratConst A (j i) = _ := congrArg J.gauge (hj i)
  rw [u]
  exact inv_mul_cancel_right _ _


variable [ChartedAPI R.k] [S.Store]

set_option backward.isDefEq.respectTransparency.types false in
lemma poles_test {B : R.Alg} [IsDomain A] (φ : A ⟶ B) (hi : Function.Injective φ.hom) :
    Function.Injective (S.poles.map φ) := by
  have r : Reduced (Spec A) := by
    intro C x
    apply (mem_red _).mpr
    exact FLocal.of_forall (fun f => ⟨A,inferInstance,𝟙 A,fun _ => trivial,x ≫ f,by simp⟩)
  have d : DenseRange (ptMap (Spec.map φ)) := by
    have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom.toRingHom).mpr
      (by rw [(RingHom.injective_iff_ker_eq_bot φ.hom.toRingHom).mp hi]; exact bot_le)
    refine ((ptSpec A).symm.surjective.denseRange.comp h (ptSpec A).symm.continuous).mono ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(ptSpec B).symm x, (ptSpec A).injective (by simp; rfl)⟩
  intro x y e
  obtain ⟨a,hx⟩ := S.exists_poleBound x
  obtain ⟨b,hy⟩ := S.exists_poleBound y
  have u := hx.mono (le_max_left a b)
  have v := hy.mono (le_max_right a b)
  have := (Store.pqp (S:=S) (max a b)).qcSepScheme
  have h : ofPoint u.lift = ofPoint v.lift := by
    refine QcSepScheme.separated.ext_dense r (Subsingleton.elim ..) _ d ?_
    rw [← ofPoint_map,← ofPoint_map]
    congr 1
    apply app_injective (S.coreIncl _)
    rwa [Hom.naturality,Hom.naturality,u.coreIncl_lift,v.coreIncl_lift]
  have h' := congrArg (fun f => Hom.app f (𝟙 A)) h
  simp only [ofPoint_app, Space.map_id] at h'
  rw [← u.coreIncl_lift,← v.coreIncl_lift,h']

end Badge

namespace Shape
variable {R : Roster} (S : Shape R) [S.OrbitLaw]

/-- Agreement after changing frames to order l forces poles to coincide up to
constant J. -/
def PoleClear (l : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (b c : Badge S (CommAlgCat.of R.k K))
    (u : (S.gd l).arr _),
    (S.gd l).src.app u = b.low l → (S.gd l).tgt.app u = c.low l →
    ∃ j : R.JAll, (j • b).pole = c.pole

open Filter

lemma poleClear (kin : Badge.ConstantJ R) : ∀ᶠ l in atTop, S.PoleClear l := by
  obtain ⟨m,hm⟩ := OrbitLaw.align_all (S:=S) 0
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with l ge pos
  intro K _ _ _ _ b c u src tgt
  obtain ⟨r,x,hx⟩ := Race.arrow_surj (by exact_mod_cast pos) u
  have eq : Actor.lower le_top (Race.token ⊤ r) = u.actor := by
    rw [← hx,Race.lower_token]; rfl
  let d := b.act _ (r.fits ⊤)
  have e : d.low l = c.low l := by
    rw [Badge.low_act,← tgt]
    exact (S.atlasAct l).act_congr (k:=u.fits) eq src.symm
  have e' : c.low m = d.low m := by
    rw [← d.forget_low (show (m : ℕ∞) ≤ l from by exact_mod_cast ge), e, c.forget_low]
  obtain ⟨a,h,ha,-⟩ := hm K d c.data e'
  obtain ⟨j,hj⟩ := Badge.allKin kin (b:=d.act a h) (c:=c) ha
  refine ⟨j,?_⟩
  rw [← hj,Badge.pole_smul,Badge.pole_smul,Badge.pole_act]
  rw [Badge.pole_act]

section
omit [S.OrbitLaw]

lemma clears_to_ring [ChartedAPI R.k] [S.Store] [S.Tidy]
    {l : ℕ} (hl : S.PoleClear l)
    {A : R.Alg} [PerfectRing A R.p] [IsDomain A]
    {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (φ : A ⟶ CommAlgCat.of R.k K) (hi : Function.Injective φ.hom)
    (b c : Badge S A) (u : (S.gd l).arr (CommAlgCat.of R.k K))
    (src : (S.gd l).src.app u = (b.map φ).low l) (tgt : (S.gd l).tgt.app u = (c.map φ).low l) :
    ∃ v : (S.gd l).arr A, (S.gd l).src.app v = b.low l ∧ (S.gd l).tgt.app v = c.low l := by
  obtain ⟨j,hj⟩ := hl K _ _ u src tgt
  rw [← Badge.map_smul,Badge.map_pole,Badge.map_pole] at hj
  obtain ⟨a,h,rfl⟩ := (Badge.pole_eq_iff ..).mp (Badge.poles_test φ hi hj)
  refine ⟨⟨b.low l,Actor.lower le_top a,h.lower _⟩,rfl,?_⟩
  rw [Badge.low_act]; rfl

lemma clears_badge {l : ℕ∞} (pos : 0 < l) {a : ℤ} (h : S.Clear l a)
    {A : R.Alg} [PerfectRing A R.p] [IsDomain A] (v : VClosed A)
    (x : S.atlas l A) (hx : point x ⊥ ∈ S.fog l) : ∃ b : Badge S A, b.low l = x := by
  obtain ⟨z,rfl⟩ := jet_surj pos x
  have hh (P : PrimeSpectrum A) :
      point ((S.forget le_top).app (jet ⊤ z)) P ∈ S.fog l := by
    rw [forgetJet]
    have t : (⊥ : PrimeSpectrum A) ⤳ P := (PrimeSpectrum.le_iff_specializes ..).mp bot_le
    exact (t.map (continuous_point _)).mem_closed (S.isClosed_fog l) hx
  obtain ⟨b,hb,-⟩ := h v _ hh
  exact ⟨b,by rw [Badge.low,hb,forgetJet]⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
