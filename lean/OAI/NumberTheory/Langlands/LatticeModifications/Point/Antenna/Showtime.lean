module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Ballet
public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Radio
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Showtime

One bank in a near probe layout. Invoke radio in the bank, one
stationary rate and test for all stamp-neighborhood customers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  [GenericKit.{0}] [VelocityKit.{0}]
  {a : Antenna S B b f t}

open Hijack FieldSetup Scope Quake Real

variable {D : Dress} {h : a.s.Wears D} {i : a.I} {c : a.Center i}
  {client : Client b D} {K : Set (Offset S.n F)} {air : a.Airspace}
  {n : ℕ} {L θ α r u : ℝ} {P : SeedPatch (a.s.q i) false}

local notation "micro" => a.s.m D i

namespace Glide

variable {s : Skater S f D (a.s.m D i)} (z : a.Glide h c client s air K n L)

include z

private lemma bulbcast (k) (g) :
    Broadcasting s.proj.hire s.proj.g (some k) (a.color i)
      (a.lampFilm h c s.proj g) (a.lit c g) := by
  intro j
  rw [lampFilm,lamp_path,dial,z.tone k j]
  rfl

private lemma songcast (k) (x) :
    Broadcasting s.proj.hire s.proj.g (some k) (a.color i)
      (a.film s.proj x) (a.customer h client x) := by
  intro j
  rw [a.film_path h,dial,z.tone k j,z.sound.badge k j]
  rfl

private lemma customer
    (mark : a.StarsIn c P) {e X} (adm : a.AdmitsVisits h client P u r n e X)
    {g} (hg : g ∈ s.diag) {x d} (near : a.SurfaceNear h client P u r s x d) :
    Reel.Reasonable (a.film s.proj x) (micro).coarse ∧
    Customer P.root (a.lit c g) micro a.pulseWeight u r
      ((a.read h x).offset (x.offset client.badge)) d := by
  obtain ⟨j,visit,cube⟩ := near g hg
  have stamp := visit.2
  refine ⟨(z.shift.test x (adm.allows visit)).2,
          ⟨⟨_,cube,?_⟩, stamp.depth, stamp.pitched, stamp.shell, stamp.exact⟩⟩
  have focus : Planted (a.lit c g) P _ := (StarsIn.planted _ mark).offset g
  rw [(focus.offset _).label, mul_inv_cancel_left]
  exact ((adm.planted visit).offset _).label

end Glide

variable {s : Skating S f D (a.s.m D i) θ α}

namespace Glide
variable (z : a.Glide h c client s.skater air K n L) (j : s.card.I)

local notation "bulb" => a.lampFilm h c s.skater.proj (s.skater.center j)
local notation "wire" => s.skater.proj.hire
local notation "freq" => s.skater.proj.g
local notation "bank" => some (s.right j)
local notation "wave" => OnAir t (a.choir i) wire freq bank a.finalColor (a.color i)
  a.pulseWeight u (1-θ) α r P.root j.val bulb (a.lit c (s.skater.center j))

include z

private lemma stripe
    (mark : a.StarsIn c P) {e X} (adm : a.AdmitsVisits h client P u r n e X)
    (hu : 0 < u) (mass : (freq).mass micro bank = s.card.mass j.val) (onAir : wave) :
    Nonempty (a.Stripe h c s u (a.SurfaceNear h client P u r s.skater) j) := by
  obtain ⟨pen,pitch,hpitch,fits,live⟩ := onAir
  rw [mass,sub_sub_cancel] at hpitch fits
  have acc {x d} (near : a.SurfaceNear h client P u r s.skater x d) :=
    have w := z.customer mark adm (s.skater.eq_center j) near
    live _ w.1 w.2 (z.songcast (s.right j) x)
  refine ⟨⟨pitch,hpitch,pen,fits _ ?_ ?_,fun h => (acc h).1,?_⟩⟩
  · exact inferInstanceAs (Subsingleton ↥({s.skater.center j} : Finset _))
  · rintro ⟨g,hg⟩
    have : g = s.skater.center j := Finset.mem_singleton.mp hg
    subst g
    exact ⟨rfl,(mul_assoc ..).le⟩
  · intro x d hx
    rw [mul_comm _ pitch]
    apply (acc hx).2.trans
    apply div_le_div_of_nonneg_left hu.le (zero_lt_one.trans_le z.shift.cap)
    exact le_self_pow₀ z.shift.cap (by decide)

private lemma broadcast
    (mark : a.StarsIn c P) (hu : 0 < u) {U}
    (radio : Radio a.l t a.s.shape false a.finalColor a.pulseWeight (1-θ) α r U micro)
    (color : a.color i ∈ U)
    (ready : s.curl.Ready client r) (hr : 0 < r)
    (mass : s.card.mass j.val ∈ Set.Icc (1/Rates.rawCap micro) (Rates.rawCap micro))
    (hot : ∀ x, a.s.r.Allows D.hull n i x → ∀ j r,
       (a.s.music D i x j r).Bounded (exp ((micro).lg^2))) :
    wave := by
  rw [← s.right_mass ready] at mass
  have inside := z.sound.diag _ (s.skater.eq_center j)
  refine radio z.shift.valid _ color rfl hu mass ?_ mark.string (z.shift.bulb inside)
    (z.bulbcast (s.right j) _) ?_
  · intro k
    have d := s.pointed ready j
    exact ⟨d.variant k,d.reads k,
      ⟨(neg_nonpos.mpr hr.le).trans (d.recut k).1,(d.recut k).2⟩,d.coarse k⟩
  · intro k
    exact hot _ (z.shift.reach.lamp c z.shift.on _ inside) _ _

end Glide

lemma ballerina [HaveTrajectory] (law : Law a.l t) : a.Ballerina := by
  have ord : Ordered a.o.p a.s.shape false a.finalColor := by
    have := a.s.climate.chamber b a.hub
    rwa [a.s.side b a.slot,a.slot] at this
  rintro θ ⟨pos,lt⟩
  have tol : 1-θ ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨α,ha,r,hr,U,hU,radio⟩ := law a.s.ordinary ord a.s.native
    (fun i => (a.leg i).symm) tol
  refine ⟨α,ha.1,r,hr.1,?_,?_⟩
  · rw [← lt_div_iff₀ (exp_pos _),one_div,← exp_neg]
    exact lt_of_lt_of_le (by linarith [hr.2]) (add_one_le_exp _)
  intro μ p D h client K _ air n
  refine Eventually.frequently ?_
  have pos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  refine pos.mono fun u hu => ⟨r,hr.1,?_⟩
  obtain ⟨C,hot⟩ := a.hot n
  have high : ∀ᶠ m in comap Micro.M atTop, C ≤ exp (m.lg^2) :=
    (tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_log_atTop.comp tendsto_comap))).eventually_ge_atTop _
  have top := rawCap_top.comp (a.late h)
  filter_upwards [hot h, (a.late h).eventually high, (a.late h).eventually radio,
    (a.s.climate.colors b a.hub).eventually (eventually_mem_set.mpr hU),
    top.eventually_ge_atTop p.L,
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop top).eventually (ge_mem_nhds p.pos)]
    with i hot high radio color cap tiny c _ s qual _ z P mark e X adm
  refine ⟨⟨fun j => Classical.choice (z.stripe j mark adm hu
    (s.right_mass qual.ready _) ?_)⟩⟩
  apply z.broadcast j mark hu radio color qual.ready hr.1
  · exact ⟨tiny.trans (qual.stable.2.2 j),
      le_trans (Finset.single_le_sum (f := fun k : s.card.I => s.card.mass k.val)
        (fun k _ => k.property.le) (Finset.mem_univ j)) (qual.stable.2.1.trans cap)⟩
  · exact fun x hx j r => (hot x hx j r).2.mono high

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
