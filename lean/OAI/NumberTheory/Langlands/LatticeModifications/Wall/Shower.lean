module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scan.Splash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.SpaceOpen

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R} {r : Reed S} {D : Setting R} {A : R.Alg}


namespace Scan.SplashStable
open Space

variable {p : Scan D r} (h : p.SplashStable)

private def shower : Reed S where
  level := r.level
  Y := (r.Y.onSet p.splash).space
  base := (r.Y.onSet p.splash).ι ≫ r.base
  act := {
    act := fun a y ha => ⟨r.act.act a y.1 ha, h y.1 a ha y.2⟩
    app_act := fun _ _ _ => rfl
    map_act := fun f a y ha => Subtype.ext (r.act.map_act f a y.1 ha)
    act_one := fun y => Subtype.ext (r.act.act_one y.1)
    act_mul := fun a b y ha hb => Subtype.ext (r.act.act_mul a b y.1 ha hb)
  }
  e := ⟨le_rfl, fun _ => rfl, fun a y ha => r.e.action a y.1 ha⟩

private def map : h.shower.layer.reed.Map r :=
  (Reed.Map.down _).trans
    ⟨(r.Y.onSet p.splash).ι,
      Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl),
      fun _ => (S.forget_refl _).symm⟩

private lemma inj : Function.Injective (fun x : h.shower.layer.sp A => h.map.f.app x) :=
  fun _ _ e => h.shower.dry_injective (Subtype.ext e)

private lemma mem (x : h.shower.layer.sp A) (b) : point (h.map.f.app x) b ∈ p.splash :=
  (h.shower.dry x).2 b

private lemma base (x : h.shower.layer.sp A) :
    r.base.app (h.map.f.app x) = h.shower.layer.spBase.app x :=
  h.shower.dry_over x

private lemma lifts [PerfectRing A R.p] (i : Inspector S A) (d : D.Stone) :
    ∃ x, h.map.f.app x = p.pick i d := by
  obtain ⟨x, e⟩ := h.shower.dry_surjective ⟨p.pick i d, p.pick_splash i d⟩
  exact ⟨x, congrArg Subtype.val e⟩

private lemma read [Gutters R] (hr : r.Valid) :
    ∃ v : Reading D h.shower.layer, h.map.Reads v.scan p := by
  choose pick ep using fun {A : R.Alg} [PerfectRing A R.p] (i : Inspector S A) (d) => h.lifts i d
  refine ⟨⟨pick, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ i d => ep i d⟩
  · intro A _ i d
    rw [← h.base, ep]
    exact p.base ..
  · intro A B _ _ f i d
    apply h.inj
    dsimp only
    rw [ep]
    exact (h.map.f.naturality _ _).trans (by rw [ep, p.map])
  · intro A _ i d a ha
    apply h.inj
    dsimp only
    rw [ep]
    exact (h.map.eqv.act _ _ _).trans
      ((r.act.act_congr rfl (ep i d)).trans (p.reframe i d a ha))
  · intro A _ i d j
    apply h.inj
    dsimp only
    rw [ep, ep, p.shift]
  · intro A _ i x
    have e (d) : pick i d = x ↔ p.pick i d = h.map.f.app x :=
      (ep i d) ▸ h.inj.eq_iff.symm
    simp only [e]
    exact p.lc ..
  · intro K _ _ _ _ i x e
    obtain ⟨d, ed⟩ := p.splash_hit hr ⟨K⟩ i _ ((h.base x).trans e).symm (h.mem x _)
    exact ⟨d, h.inj ((ep i d).trans ed)⟩

private lemma valid [ChartedAPI R.k] (hr : r.Valid) (ho : IsOpen p.splash) :
    h.shower.Valid := by
  have hv := openImm_onSet ho
  refine ⟨hr.chart.openImm hv, ?_⟩
  intro U u hu
  change Etale (u ≫ _ ≫ r.base)
  erw [← Category.assoc]
  exact hr.etale (hu.comp hv.etale)

end Scan.SplashStable

private lemma reads_unique [Gutters R] (hr : r.Valid) {p : Scan D r}
    {X : Screen D S} {f g : X.toLayer.reed.Map r}
    (ef : f.Reads X.reading.scan p) (eg : g.Reads X.reading.scan p) : f = g := by
  have e : f.f = g.f := by
    apply Clear.ext hr.rainDiag (fun x => (f.base x).trans (g.base x).symm)
    intro P x
    obtain ⟨i, hi⟩ := gutter_watch P (X.spBase.app x)
    obtain ⟨d, rfl⟩ := X.reading.surj i x hi.symm
    exact (ef i d).trans (eg i d).symm
  cases f; cases g; cases e; rfl

/-- Cut away unattained sheets: the new reading on an open of the given Reed
    datum is surjective. Level unchanged. -/
theorem Scan.open_of_gutters
    [ChartedAPI R.k] [MiniEtaleAPI R.k] [WetAPI R] [Gutters R]
    (p : Scan D r) (hr : r.Valid)
    (qp : PerfectQP (S.atlas r.level)) (lift : Scan.CanLift S) :
    ∃ X : Screen D S, X.Valid ∧ X.level = r.level ∧
      ∃ m : X.toLayer.reed.Map r, OpenImm m.f ∧ m.Reads X.reading.scan p := by
  have h := p.splash_stable hr lift
  have ho := p.splash_open qp hr
  obtain ⟨v, ev⟩ := h.read hr
  exact ⟨⟨_, v⟩, WetAPI.layer (h.valid hr ho), rfl, h.map,
    (OpenImm.of_isIso h.shower.openDry).comp (Space.openImm_onSet ho), ev⟩

theorem rainy_of_gutters (R : Roster)
    [ChartedAPI R.k] [MiniEtaleAPI R.k] [WetAPI R] [Gutters R]
    (qp : ∀ (S : Shape R) (n : ℕ), PerfectQP (S.atlas n))
    (lift : ∀ S : Shape R, Scan.CanLift S) : Rainy R where
  realize p hr := by
    obtain ⟨X, hx, hl, m, _, hm⟩ := p.open_of_gutters hr (qp _ _) (lift _)
    exact ⟨X, hx, ⟨m, hm⟩, hl⟩
  unique _ hr := reads_unique hr

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
