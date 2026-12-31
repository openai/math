module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Icebox
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Hostess
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Lumen

import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Frazil
import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Hectare
import Mathlib.Tactic.Linarith

/-!
# Cooling the chalet

Turn tray-crediting low sensor shows into refunds by Hostess. The tray area
of interest is uniformly bounded, so the thin boundary layer loss allowed
by Buffet finance is affordable.

The low shows are required to work just at the single auxiliary aperture μ
slightly above the lease aperture. All cold patches are covered; only the
single *marked* tray entry skips payment through μ.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Supply Drift Wall _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
    {S : FieldSetup F} {B : Backdrop}

public lemma Beacon.Hostess.sub [Serre.Available.{0}]
    {I} {o : Beacon B I} {l : S.Scope o.p} (h : o.Hostess l) (s : Study l I) :
    s.Subsidized o := by
  obtain ⟨W,win⟩ := h.serve s
  obtain ⟨q,hi⟩ := exists_rat_gt W
  filter_upwards [eventually_ge_atTop q] with R le D eq wear
  have hi : W < D.W := by rw [eq]; exact hi.trans_le (by exact_mod_cast le)
  exact fun _ _ m _ => win wear hi m

namespace Antenna

variable {hub : Col} {f : Face} {t : Tuner}
    (a a' : Antenna S B hub f t)

public abbrev berg : a.Chalet :=
  ⟨a.s.shore,a.s.cove,a.s.blot.foot a.l,fun T {_} P d => a.s.U.sees (P.snow T d)⟩

omit [VelocityKit] in
private lemma flux {b : Buffet} (n : b.n = S.clock.totalDim) :
    b.FitsFlux a.s.blot.flux where
  nn h := a.s.blot.flux_nonneg a.s.native.pos h.le
  mono h := a.s.blot.flux_mono a.s.native.pos h.le
  mul x y := by rw [n]; unfold Blot.flux; rw [mul_pow,mul_div_assoc,mul_div_assoc]

private lemma excess {ε : ℝ} (p : 0 < ε) :
    ∃ μ > a.s.u, ∀ D,
      (a.s.lease a.o D).r μ < (a.s.lease a.o D).r a.s.u + ε := by
  obtain ⟨μ,pos,k⟩ :=
    (eventually_mem_nhdsWithin.and
     ((a.s.blot.rent_continuous.continuousWithinAt
       (s:=Set.Ioi a.s.u) (x:=a.s.u)).eventually (gt_mem_nhds (lt_add_of_pos_right _ p)))).exists
  refine ⟨μ,pos,fun D => ?_⟩
  change a.s.t.sched.sigma D.hull * _ < a.s.t.sched.sigma D.hull * _ + ε
  rw [a.s.sigma,one_mul,one_mul]
  exact k

omit [GenericKit] [VelocityKit] in
private lemma loss {u v x ε : ℝ} (p : 0 < ε) (h : u < v + ε) (k : x ≤ ε) :
    x + u < v + 3*ε := by linarith

variable [Serre.Available.{0}] {a a'}

public theorem chill [HaveLocale] (h : a.o.Hostess a.l)
    (skate : ∀ R : a.berg.Race,
      (R : Set a.s.shore.Coast).Pairwise Shape.Coast.Apart →
      ∀ z μ, a.s.u < μ → ∃ W : ℝ,
        ∀ D : Dress, W ≤ D.W → a.s.Wears D → a'.s.Wears D →
          ∀ (T : a.berg.Rink) V, T.Spaced R V →
          ∀ k, T.foot k = a.s.blot.foot a.l →
          ∃ G : Show S f D, a.Good a' G z ∧
            ∀ P, a.Watches G P → ∀ (d' c : ℝ), 0 < c →
              ∃ᶠ u in 𝓝[>] (0:ℝ), P.Credit T k d' u c μ) :
    a.berg.Chill a' := by
  intro race team n C _ ε p z
  obtain ⟨d',focus⟩ := a.s.cove_focus
  obtain ⟨μ,pos,fee⟩ := excess a p
  have pos' := a.s.pos.trans pos
  obtain ⟨j,hj,win⟩ := h.award a.s team.apart n
  obtain ⟨W,play⟩ := skate race team.apart z μ pos
  obtain ⟨q,late⟩ := Buffet.late W C hj hj
  refine ⟨q,μ,hectares race * a.s.blot.flux C,?_⟩
  intro b dim _ eq high G funds _ _ _ T neat D together
  obtain ⟨V,sp⟩ := neat.spaced
  obtain ⟨k,r,m⟩ := neat.has
  have late := late funds.toGood eq high
  rw [← together.width] at late
  obtain ⟨sho,good,get⟩ :=
    play D late.1.le together.lead together.partner T V sp k m
  refine ⟨sho,good,?_⟩
  obtain ⟨cost,bill⟩ := funds.grant (by rw [eq]) sp.hectares (flux a dim)
  intro P watch
  filter_upwards [self_mem_nhdsWithin,
    b.tiny focus.pos ((a.s.shape.arr false).boxSpeed a.o.p a.s.blot.w)] with ρ pρ widths
  have fit := funds.fit pρ
  rw [← Buffet.give_eq pρ] at bill
  refine ⟨_,cost,?_⟩
  intro E in_snow sub g soft cheap
  exact win P sp neat.few r m focus (funds.room_pos pρ) widths late.2.2 (funds.fee pρ).le pos'.le fit
    (loss p (fee D) bill)
    (get P watch d' _ (pos'.trans fit))
    (fun _ hy => (P.rich_abroad sub soft).le
      (Surface.Covers.down (Surface.Covers.subdomain hy in_snow) cheap))

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
