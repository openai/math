module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Varieties.Loops
public import OAI.NumberTheory.Langlands.NearDisc.NearAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.IntegralChart

/-!
# Applying disc rigidity

We derive transport along analytic arcs by the near-disc comparison
for continuous representations of the loop group.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Varieties

open AlgebraicGeometry.Langlands

open EtaleTheory Var NearDisc Topology Filter

set_option autoImplicit false

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace UnitDisc

def clip (t : K) : unitBall K :=
  if h : ‖t‖ ≤ 1 then ⟨t,h⟩ else 0

omit [LocalFld K] in
lemma clip_eq : ∀ᶠ t : K in 𝓝 0, (clip t).val = t :=
  (continuous_norm.continuousAt.eventually
    (ge_mem_nhds (by simp : ‖(0 : K)‖ < 1))).mono fun t h =>
      by simp [clip, show ‖t‖ ≤ 1 from h]

def ev (t : K) : TateAlg Unit K →ₐ[K] K :=
  TateAlg.eval _ (fun _ => (clip t).val) fun _ => PowerBounded.of_norm_le_one (clip t).property

lemma ev_X (t : K) : ev t (TateAlg.X ()) = (clip t).val :=
  TateAlg.eval_X ..

lemma continuous_ev (t : K) : Continuous (ev t) :=
  TateAlg.continuous_eval ..

end UnitDisc

open UnitDisc

variable {p : ℕ} [Fact p.Prime]

namespace Seat

variable (s : Seat K p)

omit [IsUltrametricDist K] in
lemma norm_incl (x : K) : ‖s.incl x‖ = ‖x‖ := by simpa using s.iso.dist_eq x 0

def arg (t : K) : D p :=
  ⟨s.incl (clip t).val,(mem_unitBall _).mpr (by rw [norm_incl]; exact (clip t).property)⟩

lemma arg_zero : s.arg 0 = 0 :=
  Subtype.ext ((congrArg s.incl clip_eq.self_of_nhds).trans (map_zero _))

lemma fixed_arg (g : s.G) (t) : g • s.arg t = s.arg t :=
  Subtype.ext (s.fixed g _)

lemma tendsto_arg : Tendsto s.arg (𝓝 0) (𝓝 0) := by
  apply tendsto_subtype_rng.mpr
  have h : Tendsto s.incl (𝓝 0) (𝓝 0) := map_zero s.incl ▸ s.iso.continuous.tendsto 0
  exact h.congr' (clip_eq.mono fun _ e => congrArg s.incl e.symm)

/-- As `RingHom.toNatAlgHom`, but allowing any ℕ-algebra instances. -/
def promote {A B : Type} [CommSemiring A] [CommSemiring B] [Algebra ℕ A] [Algebra ℕ B]
    (z : A →+* B) : A →ₐ[ℕ] B where
  toRingHom := z
  commutes' n := DFunLike.congr_fun (Subsingleton.elim (z.comp (algebraMap _ _)) (algebraMap _ _)) n

/-- Family on the geometric disc. -/
lemma family :
    ∃ f : D p → TateAlg Unit K →+* Cp p,
    (∀ a, ∃ u : Series p, ∀ x, eval x u = f x a) ∧
    (∀ (g : s.G) x a, g • f x a = f (g • x) a) ∧
    (∀ t a, s.incl (ev t a) = f (s.arg t) a) := by
  let u := promote ((algebraMap _ (Series p)).comp s.incl)
  have h : ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C * ‖x‖ :=
    ⟨1,fun x => by change ‖algebraMap _ _ (s.incl x)‖ ≤ _; simp [norm_incl]⟩
  let w := TateAlg.aeval u TateAlg.X h TateAlg.powerBounded_X
  let f (x : D p) := (eval x).toRingHom.comp w.toRingHom
  have c (x) : Continuous (f x) :=
    (TateAlg.continuous_eval ..).comp (TateAlg.continuous_aeval ..)
  have fC (x a) : f x (algebraMap _ _ a) = s.incl a :=
    (congrArg (eval x) (TateAlg.aeval_algebraMap u TateAlg.X h TateAlg.powerBounded_X a)).trans
      ((eval x).commutes (s.incl a))
  have fX (x i) : f x (TateAlg.X i) = x.val :=
    (congrArg (eval x) (TateAlg.aeval_X u TateAlg.X h TateAlg.powerBounded_X i)).trans (eval_X x)
  have unique (x : D p) (z : TateAlg Unit K →+* Cp p)
      (hz : Continuous z) (hC : ∀ a, z (algebraMap _ _ a) = s.incl a)
      (hX : ∀ i, z (TateAlg.X i) = x.val) (a) : z a = f x a := by
    have : promote z = promote (f x) :=
      TateAlg.algHom_ext hz (c _) (fun a => (hC a).trans (fC x a).symm)
        (fun i => (hX i).trans (fX x i).symm)
    exact DFunLike.congr_fun this a
  refine ⟨f,fun a => ⟨w a,fun _ => rfl⟩,fun g x => ?_,fun t => ?_⟩
  · let z := MulSemiringAction.toRingHom (Gp p) (Cp p) g.val
    exact unique _ (z.comp (f x)) ((continuous_const_smul g.val).comp (c _))
      (fun a => (congrArg z (fC x a)).trans (s.fixed g a)) (fun i => congrArg z (fX x i))
  · exact unique _ (s.incl.comp (ev t).toRingHom)
      (s.iso.continuous.comp (continuous_ev t))
      (fun a => congrArg s.incl ((ev t).commutes a)) (fun _ => congrArg s.incl (ev_X t))

end Seat

variable {R : Type} [CommRing R] (s : Seat K p) (o : etale.Pt (spec R))

lemma has_disc (base : etale.PathBase (spec R)) (j : R →+* TateAlg Unit K) :
    ∃ d : Disc s.G o, ∀ t,
      s.incl.comp ((ev t).toRingHom.comp j) = d.point (s.arg t) := by
  obtain ⟨f,an,eq,k⟩ := s.family
  exact ⟨⟨fun x => (f x).comp j, fun r => an (j r), fun g x r => eq g x (j r),
    fun _ => (base.journey o _).some⟩,fun t => RingHom.ext fun r => k t (j r)⟩

omit [IsUltrametricDist K] in
lemma wheel_carries (d : Disc s.G o) (g : s.G) (x) (e : g • x = x) :
    Carries (d.path x) (d.wheel g x) (d.step g x x e).journey := by
  have h (y) (h : g • x = y) : (d.wheel g x).trans (d.path y) =
      (d.path x).trans (d.step g x y h).journey := by
    subst y; exact d.wheel_path ..
  exact h x e

variable [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData]
  [NearDisc.API] [LocalGeometricity] [LocalWDChangeAPI]
  {Y : Var R} {l : ℕ} [Fact l.Prime] {i : ℕ}

lemma travel (base : etale.PathBase (spec R)) (m : LoopMatrices s Y l i o) :
    Travel Y l i (ev (K := K)) := by
  intro j
  obtain ⟨d,k⟩ := has_disc s o base j
  let c (x) (σ) := m.rep (d.wheel (s.gal σ) x)
  have h (t X) (b : Y.BaseOver ((ev t).toRingHom.comp j) X) : Shows X i (c (s.arg t)) :=
    m.shows _ _ (k t) X b (d.path _) _ fun σ =>
      ⟨(d.step _ _ _ (s.fixed_arg (s.gal σ) t)).w,
        wheel_carries _ _ d _ _ (s.fixed_arg _ t)⟩
  have H (X) (b : Y.BaseOver ((ev 0).toRingHom.comp j) X) : Shows X i (c 0) := s.arg_zero ▸ h 0 X b
  by_cases e : l = p
  · subst l
    refine (s.tendsto_arg.eventually
      (NearDisc.API.here base s.isOpen d m.rep m.continuous)).mono ?_
    rintro t ⟨M,u,f,g⟩ X X' b b'
    exact (H X b).here (h t X' b') s u f (fun σ => g (s.gal σ) (s.fixed_arg _ t))
  · refine (s.tendsto_arg.eventually
      (NearDisc.API.away e base s.isOpen d m.rep m.continuous)).mono ?_
    rintro t ⟨M,u,g⟩ X X' b b'
    exact (H X b).away (h t X' b') u (fun σ => g (s.gal σ) (s.fixed_arg _ t))

open _root_.CategoryTheory in
public theorem discLaw [Concrete] [Spread] [Mobile] : DiscLaw where
  descend {K} _ _ _ X l _ i := by
    obtain ⟨R,m,_,_,⟨u⟩,_⟩ := moving_model X (𝟙 X.obj) i l l
    obtain ⟨s⟩ := Seat.exists_seat K (resChar K).val rfl
    obtain ⟨v⟩ := loopMatrices s u R.inc
    exact ⟨R,m.var,m.over,_,_,_,inferInstance,ev,TateAlg.X (),continuous_ev _,
      clip_eq.mono (fun t h => (ev_X t).trans h), travel s _ (etale.pathBase _) v⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Varieties
