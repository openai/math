module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Cruise.Boarding.ExchangeTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Engine
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainVolume

/-!
# Exact drawer in the calendar exchange

We require that actual heat toasts the specific volume at a limiting
climate (a property already used within the proof of caching). Thus
a compact volume album and dial suffice for all exact returns near a
limiting climate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

open Supply Vacuum Filter Costume Emission
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {I J : Type} {U : UFrame I} {V : UFrame J}

open Kiln Cruise.Boarding

/-- A warmed drawer. Guests anywhere in this set are heated at their
specific volume with this dial; the album records these volumes. -/
structure Drawer (P : Plate l E s) (q : Fuel) (f : Face) (L : Set (Terrain l y))
    (D : Dial) (W : Album) : Prop where
  entry : ∀ t ∈ L, ∃ θ, W.vol θ = t.volume f
  heat {I : Type} {U : UFrame I} {T : I → Terrain l y} {t e m R tray}
      (g : Face) :
    Guest P U f T t e m R tray → t ∈ L →
      Toast P U e m R g q.d (fun i => q.rates (T i).sched (tray i)) D (t.volume f)

structure Pantry (P : Plate l E s) (q : Fuel) : Prop extends Hotel P q where
  pick {y : ℕ → S.QuakeShape} {f : Face} {t : Terrain l y} :
    Terrain.Fits f t →
    ∃ L D W, Terrain.NearFit f t L ∧ Drawer P q f L D W

variable {P : Plate l E s} {q : Fuel}
  {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {m : T.Records} {f : Face} {r : I → Schedule S.clock}
  {c : Cruise P x v m y} {t : Terrain l y} {B : ℝ} {R : Tray} {tray : I → Tray}
  {D : Dial} {W : Album} {L : Set (Terrain l y)} {u : ℝ}

/-- Exact variant of `Hosts.back`, same proof with specified premium. -/
private lemma Drawer.pay [SprintKit]
    (hosts : Drawer P q f L D W) (pos : 0 < q.d)
    (z : LaneRace U m f R tray)
    (j : Boarded c q U R.badges f r B t u) (tl : t ∈ L) (b : 0 < B) (g : Face) :
    Return c U R g q.d (fares q r tray)
      (temper D (B:=envelope f B) envelope_pos) (net (fun _ => u) (t.volume f)) := by
  have e := j.toExcursion.guest z (by rfl)
  have w := hosts.heat g e tl
  have up : u ∈ Set.Icc (max B 1)⁻¹ (max B 1) :=
    ⟨(inv_anti₀ b (le_max_left ..)).trans j.within.1, j.within.2.trans (le_max_left ..)⟩
  let actual := fares q c.targetSched (fun w => tray w.1)
  have ex : Exchange (c.flat U) R actual (fun w => fares q r tray w.1)
      (fun _ => u) (envelope f B) := by
    refine ⟨(e.day.sprint pos).1,fun i _ =>
        lt_of_lt_of_le (by positivity) up.1,?_,?_⟩
    · intro x hx
      have g := z.face (Finset.mem_image_of_mem _ hx)
      apply (j.price.lim _ g).congr
      intro w
      dsimp only [fares,actual,Fuel.rates]
      rw [mul_div_mul_left _ _ (q.swift_pos _).ne']
      rfl
    · intro Z s
      refine allowances (fun _ => u) (fun _ => up) Z (s.trans ?_)
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image_of_mem _ (z.face (Finset.mem_image_of_mem _ hx))
  refine ⟨?_,⟨ex.heat w.steam,?_⟩,?_⟩
  · intro x hx y hy u v
    rw [← (U.bindFst c.W).map_eq, tendsto_map'_iff]
    exact ex.paid _ hx _ hy u v
  · intro n T A Y hd dt m ε mp ep
    filter_upwards [w.ashes T A Y hd dt m (ε/envelope f B) mp (div_pos ep envelope_pos),
      ex.costs (hd.sub ⊥)] with i w cost x f k
    refine (w x f k).trans ?_
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' envelope_pos).mpr cost.1) ep.le
  · intro A s ne
    have l := (j.small A s ne).div (ex.unit s) (ex.total_pos s).ne'
    rw [zero_div] at l
    apply l.congr'
    filter_upwards [(U.bindFst c.W).tendsto.eventually z.tray_eq] with w e
    change m.tray w.1 = tray w.1 at e
    simp only [Pi.div_apply,e]
    exact div_div_div_cancel_right₀ ((actual w).unit_pos A).ne' _ _

lemma Drawer.draw [SprintKit]
    (hosts : Drawer P q f L D W)
    (o : Hotel P q) (src : ∀ i, (x i).Ready)
    (market : ∀ i, ((x i).socket (v i)).palet.Market)
    {τ} (good : Kiln.Good (temper D (B:=envelope f B) envelope_pos) τ)
    (z : LaneRace U m f R tray)
    (j : Boarded c q U R.badges f r B t u) (tl : t ∈ L) (b : 0 < B) (g : Face) :
    ∃ θ, (cacheBook W B).vol θ = net (fun _ => u) (t.volume f) ∧
      Oracle U (R.shelf g) τ (fares q r tray) (counter x v) (pages x m)
        ((cacheBook W B).vol θ) := by
  obtain ⟨θ, e⟩ := hosts.entry t tl
  let k : Premium B := fun _ => ⟨u,
    (inv_anti₀ b (le_max_left ..)).trans j.within.1, j.within.2.trans (le_max_left ..)⟩
  have w : (cacheBook W B).vol (θ,k) = net (fun _ => u) (t.volume f) := by rw [← e]; rfl
  refine ⟨_, w, ?_⟩
  rw [w]
  exact good (j.toExcursion.baked z o src market (hosts.pay o.pos z j tl b g))

private lemma limit_tint {T : J → Terrain l y} (c : Terrain.Climate V f T t)
    (a : ℕ) (w : Col → ℝ) :
    Tendsto (fun j => (T j).volume f a w) V.f (𝓝 (t.volume f a w)) := by
  have d := c.palette.prodMk_nhds (tendsto_const_nhds (x := w))
  have h := ((S.clock.continuous_canvas f a).tendsto (t.palette f, w)).comp d
  simp only [Function.comp_def] at h
  unfold Terrain.volume
  exact h

/-- Regardless of choices in the album, its center has exactly the prescribed volume. -/
lemma drawer_center {T : J → Terrain l y}
    {b : U.Branch V} {E : U.Epoch} {z : I → ℝ} {θ : I → W.Θ} {μ : W.Θ}
    (c : Terrain.Climate V f T t)
    (pos : 0 < u) (tz : Tendsto z U.f (𝓝 u)) (tp : Tendsto θ U.f (𝓝 μ))
    (h : ∀ᶠ i in U.f, ∃ t', Terrain.Climate (b.after (E.inn i)) f T t' ∧
      W.vol (θ i) = net (fun _ => z i) (t'.volume f)) :
    W.vol μ = net (fun _ => u) (t.volume f) := by
  funext a w
  obtain ⟨r, tr, hr⟩ := Schedule.Briefing.trace (U := U) (limit_tint c a w)
    (fun i => b.after (E.inn i)) (fun _ g => E.eventually_iff.mp (b.eventually_iff.mp g))
  have s : Tendsto (fun i => W.vol (θ i) a w) U.f (𝓝 (W.vol μ a w)) :=
    ((W.continuous a).tendsto (μ,w)).comp (tp.prodMk_nhds tendsto_const_nhds)
  apply tendsto_nhds_unique s
  apply (tr.div tz pos.ne').congr'
  filter_upwards [hr,h] with i tr ⟨t',c,e⟩
  rw [Pi.div_apply, tendsto_nhds_unique tr (limit_tint c a w), e]

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
