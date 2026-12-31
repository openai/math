module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Chorus
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Tremor
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.ShortReady
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Collar

/-!
# Meromorphic sweep test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Duo

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

open _root_.CategoryTheory AG Deck Chart
open Filter

variable {O : Layer S} {Y : Deck O S.Rung} {D : Setting R} {r : Reading D O}
variable {ct : Y.Activation r e.C}
variable {K : CFF.FunctionField R.k} {T₀ : Finset K.Places} {b : BG Y.special K T₀}
  {j : Y.Chart b} {U : Finset K.Places} {δ : ℝ}

def arrow {A : R.Alg} (y : Y.space A) (i : S.Rung) :=
  core.proj R.p _ (Y.vec.app y i)

lemma arrow_map {A B : R.Alg} (g : A ⟶ B) (y : Y.space A) (i) :
    arrow (Y.space.map g y) i = g (arrow y i) := by
  unfold arrow
  rewrite [Y.vec.naturality]
  exact congrArg (fun f => (f : core R.p A ⟶ B) (Y.vec.app y i)) (core.map_proj R.p g)

def aim (x : j.Arc ct U δ) (i : S.Rung) : (F.perf x.A).B :=
  arrow x.point i

def Sheltered (ct : Y.Activation r e.C) (s : Y.special.gd.Pixel) : Prop :=
  ∀ {K : CFF.FunctionField R.k} {T} {b : BG Y.special K T}, Over b s →
    ∀ (j : Y.Chart b) (U) {δ}, 0 < δ →
    ∃ d > 0, ∀ x : j.Arc ct U δ, LegsBound x.Γ U d →
      ∀ i, ‖aim x i‖ ≤ Real.exp (-d)

def Expected (cr : Y.Crest ct) : Prop :=
  ∀ {K : CFF.FunctionField R.k} {T} {b : BG Y.special K T}
    {j : Y.Chart b} {U δ} (x : j.Arc ct U δ) (z) (d) {u : e.C.Framed} {v a},
    u.strings = x.path.strings z →
    (Tune.ofFramed u).mer.Agrees (b.backdrop.localTune (x.Γ.branch z)).mer (δ/2) →
    (x.path.evalTune z).Transfer (Tune.ofFramed u).mer a →
    Drifted e a (fun i => (arrow (x.spot z) i : F.osc.bar)) v →
    cr.friend x z d u v

variable {s : Y.special.gd.Pixel}

variable [ReadingAPI]

private lemma fair (hs : Sheltered ct s) (hb : Over b s) (l : 0 < e.L)
    {c : ℝ} (hc : 0 < c) (j : Y.Chart b) :
    j.OnShort ct fun x => ∃ d > 0, d ≤ e.L ∧ (∀ i, ‖aim x i‖ ≤ Real.exp (-d)) ∧
      ∃ r, (4+2*c)*r ≤ d ∧ x.path.tune.Size r := by
  intro w hw
  obtain ⟨k,hk,g⟩ := ReadingAPI.bound F b.backdrop
  refine ⟨_,Finset.Subset.refl T₀,hw,fun U _ _ => ?_⟩
  refine eventually_mem_nhdsWithin.mono fun δ (hp : 0 < δ) => ?_
  obtain ⟨d,hd,h⟩ := hs hb j U hp
  let z := min d e.L / (4+2*c) / k
  have hz : 0 < z := by unfold z; positivity
  refine ⟨_,lt_min hd hz,fun x _ hn =>
    ⟨_,lt_min hd l,min_le_right ..,fun i => (h x
      (fun i hi u => le_of_le_min_left (hn i hi u)) i).trans
      (Real.exp_le_exp.mpr (neg_le_neg (min_le_left ..))),k*z,?_,?_⟩⟩
  · unfold z
    exact le_of_eq (by field_simp)
  · obtain ⟨_,hx,hxy⟩ := x.follows
    exact hxy.symm.size (g _ _ hz.le (fun i hi u => le_of_le_min_right (hn i (x.sub hi) u)) hx) hp.le

variable [MotionAPI] [TubeAPI] [HarborAPI]

lemma stage_wind (h : e.Active T N) (hc : BoxReady e.C)
    {cr : Y.Crest ct} (hr : Expected cr) (hs : Sheltered ct s)
    {p w u} (hp : 0 < p) (hu : e.C.duo.Wavy p w u) :
    (stage e).Wind cr s (sumWave w) u where
  bound := hu.bound
  flat k := stage_flat hu hp.le k.curve k.allows
  sweep := by
    intro K T₀ b hb j
    obtain ⟨c,motion⟩ := MotionAPI.bounds S
    refine ((((j.short_ready ct).and (j.short_harbor ct hp)).and
      (fair hs hb h.L_pos motion.pos j)).and OnShort.conditions).mono ?_
    rintro U δ x ⟨⟨⟨ready,N,hN⟩,l,hl,le,aimx,r,hc',hx⟩,-,-,curve⟩ d - z x₀
      ⟨_,_,⟨a,rfl,rfl,rfl⟩,h₀,eq⟩ i
    let m (i) : (F.perf x.A).ball :=
      ⟨aim x i,(aimx i).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le))⟩
    have spot z i : (arrow (x.spot z) i : F.K) = (F.eval z).ball (m i) := arrow_map _ _ _
    have at₀ (i) : (F.eval z).ball (m i) = a.vec i := by
      apply Subtype.ext
      exact ((spot z i).symm.trans (congrArg (fun y => arrow y i) eq)).trans
        ((arrow_map _ _ _).trans (congrArg _ ((ct.arrived ..).vec i)))
    obtain ⟨y,vy,gy,y₀,hit⟩ := tremor h hc motion hl le hc' hx (m:=m) aimx a h₀ at₀
    refine ⟨fun z => twice (x.path.strings z) (y.strings z),fun w => ?_,
      congr (congrArg twice (eval_site_of _ _ h₀)) y₀,chorus hu curve hN (gy hN) vy i⟩
    obtain ⟨u,ue,agree⟩ := ready.collar x.follows w
    obtain ⟨k,hk⟩ := x.path.transfer w ue
    have pole : k.Pole r := by
      have := hk.pole (hx.map (F.eval w)) u.size_mer
      simpa using this
    obtain ⟨q,sat,dq⟩ := hit w hk pole
    refine ⟨_,_,⟨⟨u.toFramed,q⟩,rfl,rfl,
      congr (congrArg twice ue.symm) sat⟩,hr x w d ue agree hk ?_⟩
    exact (funext (spot w)).symm ▸ dq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
