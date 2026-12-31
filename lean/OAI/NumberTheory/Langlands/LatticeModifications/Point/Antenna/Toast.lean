module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.TorchBounds
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Torch.TorchPanel
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeBasic

/-!
# Day test for torch masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

namespace Antenna

open FieldSetup TorchBounds

variable [GenericKit.{0}] [VelocityKit.{0}] (a : Antenna S B b f t)

abbrev region : Set (Offset S.n F) := a.s.blot.mask

variable (A : a.Airspace) (n : ℕ) (s r : ℝ) (h : a.s.Wears D)
  {i : a.I} (c : a.Center i) (T : Torch S D (a.s.m D i))

/-- Day conditions for this one torch with heat parameter s and contact constant r. -/
structure Toast : Prop where
  safe : T.Sealed s B t
  day : a.Shift h c T.toProjector (T.setup s B t).band n
    (closure a.region) (Rates.cap s) (body s)
  colors : ∀ y ∈ a.s.f, (a.s.T i).colors y ∈ A.colors
  scale : Scale A.θ a.s.u r s
  pos : 0 < r
  ring : (T.setup s B t).band.Ringer S (a.s.m D i) (body s) r
    (fun j => Ink.resolution s (T.level j))
  small : ∀ x, a.s.r.Allows D.hull n i x → ∀ b ∈ D.hull,
    ∀ g ∈ a.region, ∀ z, g⁻¹ * z ∈ S.chart.cube (cinderMesh s 0) →
    (a.drift i * g)⁻¹ * (z * x.offset b) ∈ S.chart.cube (5 * cinderMesh s 0)

namespace Toast

variable {a A n s r h c T} (w : a.Toast A n s r h c T)

omit [GenericKit] [VelocityKit] in
private lemma immobile (j) (hj : j ≠ none) (g : Offset S.n F) :
    S.move j 1 = S.move j g := by
  cases j with
  | none => contradiction
  | some _ => rfl

include w

lemma hs : 0 < s := one_pos.trans_le w.scale.hs

lemma color (j : T.R.Slot) : a.tone T.toProjector j ∈ A.colors :=
  w.colors _ (a.col_mem h T.toProjector j)

lemma contacts [HaveTrajectory] {k} (cheap : T.Cheap s k) {x d z}
    (ad : a.Admitted h c d x z)
    {g} (hg : g ∈ a.region)
    (near : T.Aux s k ∨ g⁻¹ * z ∈ S.chart.cube (cinderMesh s 0)) :
    Contacts S T.g (some k) (a.film T.toProjector x)
      (a.lampFilm h c T.toProjector g) (A.θ / s * d)
      (fun j => r * ε s ^ 16 * Ink.resolution s (T.level j)) := by
  intro j
  have see := a.see h T.toProjector ad g j (A.ordered _ (w.color j))
    (mul_pos (div_pos A.pos w.hs) ad.pos) (by
      intro p
      rw [mul_right_comm _ d, mul_right_comm _ d]
      apply mul_le_mul_of_nonneg_right _ ad.pos.le
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr (Real.exp_pos _)).le)
        (A.speed _ (w.color j) _ p)
      exact (mul_le_mul_of_nonneg_left (cheap.2 j) (div_nonneg A.pos.le w.hs.le)).trans
        (div_mul_cancel₀ _ w.hs.ne').le)
  have ep : 0 ≤ r * ε s ^ 16 := mul_nonneg w.pos.le (pow_nonneg w.scale.he.1 _)
  rcases near with aux|near
  · refine ⟨1,S.okLie.chart_ok.one_mem (mul_nonneg ep (Ink.resolution_pos ..).le),?_⟩
    rw [immobile _ (aux.2 j) _]
    exact see
  refine ⟨_,?_,see⟩
  have lim := w.scale.reach.trans (mul_le_mul_of_nonneg_left
    (Ink.resolution_mono w.scale.hs (Nat.zero_le (T.level j))) ep)
  exact S.chart.cube_mono lim
    (w.small _ (w.day.reach.crowd _ ad.pos _ ad.crowd) _ (D.price_sub (T.badge j).2)
      _ hg _ near)

variable {N : T.Panel f}

omit [VelocityKit] w in
lemma contained (good : T.Netting s a.region N) : N.In (closure a.region) :=
  fun k => (good.sub k).trans subset_closure

lemma shields [HaveTrajectory] (good : T.Netting s a.region N) :
    a.Shields c (T.request s N.lights) := by
  intro d hd x hx e act
  obtain ⟨z,ad⟩ := a.admitted h w.day.on hd hx
  obtain ⟨k,cheap,g,hg,near⟩ := good.mesh z ad.mem
  refine Shot.Drowns.heat (w.day.soak (contained good) hd hx hg ?_) act
  rw [good.loss]
  refine w.ring.rings w.day.valid ?_ ?_ w.scale.he
    (mul_pos (div_pos A.pos w.hs) hd) ?_
    (w.contacts cheap ad (good.sub k hg) near)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (w.scale.charge _ cheap.1 hd)
  · exact fun j => (w.day.test x (w.day.reach.crowd _ hd _ hx)).2 j
  · exact fun j => w.day.bulb (contained good k hg) j
  · exact mul_le_mul_of_nonneg_right
      (((div_le_one w.hs).mpr (A.le.trans w.scale.hs)).trans (one_le_pow₀ w.scale.cap))
      hd.le

end Toast

def CoalLayer (V : Set (Offset S.n F)) (Z : Finset (Offset S.n F)) : Prop :=
  (∀ m, Budget m s → (Z.card:ℝ) ≤ pot m.M 0.0001) ∧
    ∀ v ∈ V, CinderSparse (a.s.blot.foot a.l) n A.ceiling t s 0 Z v

namespace Toast

variable {a A n s r h c T} (w : a.Toast A n s r h c T)
  {V : Set (Offset S.n F)}
  {N : T.Panel f}

include w

lemma mark (good : T.Netting s a.region N) (k) (j)
    (hj : T.R.summand j.1 = none) :
    CinderMark (a.s.blot.foot a.l) n A.ceiling
      (fun g : N.tiles k => a.drift i * g)
      (fun g => a.lampFilm h c T.toProjector g) j := by
  refine ⟨hj,a.s.q i,false,a.tone T.toProjector j,A.ordered _ (w.color j),
    A.norm _ (w.color j),T.hire.variant j,T.hire.recut j,?_⟩
  intro g
  have hi := w.day.reach.lamp _ w.day.on g (contained good k g.2)
  let x := a.lamp c h g
  have yr : (a.read h x).Tier n := hi.tier h.slot
  rw [show a.read h x = _ from a.read_lamp h c g] at yr
  refine ⟨_, ?_, ?_, a.lamp_path h T.toProjector c g j⟩
  · exact yr.bound false
  · exact a.addr_label ((a.focus c).site false) w.day.on.2 g

lemma glows (good : T.Netting s a.region N)
    (layers : T.Layered s (a.CoalLayer A n s V) N)
    (hv : a.drift i ∈ V) :
    a.Glows h c T s N.lights := by
  refine ⟨w.day.fine (contained good) ?_,
    fun k g => ⟨congrFun good.loss k,_,good.sub k g.prop,a.lights h c T.toProjector N k g⟩⟩
  intro k
  rcases layers k with small | ⟨⟨cheap,M,mass,main⟩,count,sparse⟩
  · refine ⟨?_,?_⟩
    · exact (show ((N.tiles k).card:ℝ) ≤ 1 by exact_mod_cast small).trans
        (Real.one_le_exp (by positivity))
    · let net := a.sprig h c T.toProjector (T.setup s B t).band N k
      have : Subsingleton net.Idx :=
        (show Subsingleton (N.tiles k) from
          Fintype.card_le_one_iff_subsingleton.mp (by simpa using small))
      exact ⟨max _ (N.loss k), le_max_left .., fun _ => le_max_right ..,
        Negative.of_subsingleton (I := net.Idx)⟩
  have fit := w.safe.fits.size
  refine ⟨count _ fit.budget, ?_⟩
  refine sparse _ hv w.day.valid (T.setup s B t) fit.level_bound (some k)
    ((pow_pos w.hs _).trans_le cheap.1) (Function.Embedding.refl _)
    (fun g : N.tiles k => a.lampFilm h c T.toProjector g) M mass
    (fun j hj => ⟨(main j hj).1.le,w.mark good k j (main j hj).2⟩) ?_
  rw [good.loss]
  exact w.scale.margin _ cheap.1

end Toast
end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
