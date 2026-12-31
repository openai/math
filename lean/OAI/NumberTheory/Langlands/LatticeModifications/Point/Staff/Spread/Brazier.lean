module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Spread.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Undersigned
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Cloche
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party.Feast
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Projector
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Smoke

/-! Spot channels suffice for pricing. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open _root_.Filter _root_.Topology Wall Supply MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [GenericKit.{0}] [VelocityKit.{0}]
    {B : Backdrop} {hub : Supply.Col} {f : Face} {tune : Tuner}
    {a a' : Antenna S B hub f tune}
    {t : Deck a.s} {R : Record t} {r : Treaty R} {D : Dress}

namespace Spread

variable [HaveLocale] {q : Spread r} (v : q.Valid)
    (sound : a.SoundWaves) (P : a.s.Party a.o D)
include v sound

private lemma priced [Serre.Available.{0}] {u} (small : q.Tiny u) {ρ}
    (coin : ρ = t.D.A.depth * u) (c : q.Channels P ρ)
    {Y : t.D.Rig} {e : R.X.Arrow Y} {cook} (ch : q.chant u e cook)
    {fee} (tends : ∀ (x : a.s.dome D) n, Tendsto (t.table P.w Y n) x.f (𝓝 (fee n x))) :
    q.b.Priced P.dance P.backing (a.chalet.snow q.tray P)
      ρ (cook.roast (a.s.home D) fee) := by
  have smoke : Smoke cook (a.s.home D) fee (t.table P.w Y) t.D.A.depth (ρ / q.v.B)
      (q.Raw P ρ) (P.snow q.tray (q.b.room ρ)) := by
    subst ρ
    refine ⟨tends,fun x hx => ?_⟩
    obtain ⟨n,allowed⟩ := (a.s.r.mem_abroad ..).mp ((a.s.r.home_subset_abroad ..) hx)
    filter_upwards [allowed, x.tendsto.eventually (sound P.w n),
      x.tendsto.eventually (v.ready.couplet e P.w)] with z ok taut reach
    obtain ⟨y,g,h,eq⟩ := reach z.2
    refine ⟨y,eq,fun hit => ⟨ok.inside, v.cold small ch h hit⟩,fun _ hit j => ?_⟩
    obtain ⟨hi,bill,fair⟩ := v.hot small ch h hit (q.b.ceiling (t.D.A.depth*u)) j
    exact ⟨hi, ⟨ok.inside,(taut _ ok).1,bill⟩,fair⟩
  have pos : 0 < ρ := coin ▸ mul_pos t.D.A.positive small.pos
  exact ⟨fun j => smoke.earns j (div_nonneg pos.le (zero_le_one.trans v.rich))
    (v.error ρ pos) (fun _ _ => (c j).pricing (v.good.ceiling pos).le), smoke.cold_region⟩

lemma heat [Serre.Available.{0}]
    (sig : r.Undersigned) (size : q.b.Sizes D)
    (awake : q.Awake P) :
    P.Heat q.b (a.chalet.snow q.tray P) r.pantry q.T q.c.m (r.labels q.tray) := by
  have lim : Tendsto (fun u => t.D.A.depth*u) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        ((tendsto_id (x := 𝓝 0)).const_mul t.D.A.depth))
    · filter_upwards [self_mem_nhdsWithin] with _ h using mul_pos t.D.A.positive h
  filter_upwards [tiny q, lim.eventually awake] with u small c
  intro _
  filter_upwards with Y
  intro e
  obtain ⟨fee,w,tends⟩ := sig P size e
  exact ⟨_,fee,a.s.r.home_subset_abroad .., w u,
    fun _ ch _ _ => priced v sound P small rfl c ch tends⟩

end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
