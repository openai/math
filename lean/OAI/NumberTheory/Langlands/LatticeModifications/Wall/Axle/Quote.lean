module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Observer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Gate

/-!
# Price criterion at transverse samples

Quotes attached to layer points from frames. Show invariant under changing the
presentation, even for approximate actor moves, by comparison after resetting.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}


variable {F : FieldOver R.toGround} {C : Scene S F}

def Quote (Z : Screen D S) (s : ℝ) (L : ℕ)
    (g : Tariff D C) (x : Z.space F.ring) (p : ℝ) : Prop :=
  ∃ (y : C.Framed) (d : D.Stone),
    Sews y s L (Z.base.app x) ∧
    Z.space.map F.red x = gate Z y.pilot.badge d ∧
    p = g y.strings d

variable {a : Axle D S} {b : a.Float}
  {X Z : Screen D S} {s : ℝ} {L : ℕ} {g : Tariff D C} {x : Z.space F.ring} {p : ℝ}
  {T : Trait S} {t : unitBall F.K} {N : Precision S}

section
variable [CabinLaw S]

lemma quote_of_arrived (high : L ≤ Z.level)
    {y : C.Framed} {d} (ha : Z.reading.Arrived t y.pilot d x) :
    Quote Z s L g x (g y.strings d) :=
  ⟨y, d, ha.data.symm ▸ CabinLaw.exactMatch y s high, ha.pick, rfl⟩

lemma Quote.step [NeZero Z.level] (h : Quote Z s L g x p)
    (q : S.inputs F.ring) (zero : S.inputs.map F.red q = 0)
    (sound : Sound C s L q) (α ha hq) :
    Quote Z s L g (Z.lift q α x ha hq) p := by
  obtain ⟨y,d,h,red,e⟩ := h
  obtain ⟨y',h',str,c,hc,badge,low⟩ := CabinLaw.simulate h zero sound ha
  refine ⟨y',d,by rwa [Z.base_lift], ?_, by rwa [str]⟩
  rw [badge,gate_act,Z.map_lift]
  exact Z.lift_congr zero low.symm red

/-- Alignment threshold requirement at the chosen level, for base sticker `X`. -/
def Pivots (a : Axle D S) (X : Screen D S) (L m : ℕ) : Prop :=
  ∀ b' : Badge S R.home, b'.low m = a.b.low m →
    ∃ (c : S.Actor ⊤ R.home) (hc : c.Fits 0),
      Actor.lower (m := L) le_top c = 1 ∧
      Actor.lower (m := X.level) le_top c = 1 ∧
      (b'.act c hc).data = a.b.data

structure SetUp (a : Axle D S) (Z : Screen D S) (L : ℕ) : Prop where
  high : L ≤ Z.level
  pivot : ∃ X, X ≤ Z ∧ X.Exhibits a.b a.U ∧ Pivots a X L Z.level

lemma Quote.reset (h : Quote Z s L g x p) (setup : SetUp a Z L)
    (watch : Watches b T L s t N g)
    (e : D.Stone) (he : Z.space.map F.red x = gate Z a.b e) :
    ∃ (y : C.Framed) (d : D.Stone), Sews y s L (Z.base.app x) ∧
      y.pilot.badge = a.b ∧ p = g y.strings d ∧
      (e ∈ a.window → d ∈ a.window) ∧ (d ∈ a.sat → e ∈ a.sat) := by
  obtain ⟨X,le,ex,hp⟩ := setup.pivot
  obtain ⟨y,d,h,red,price⟩ := h
  have low := congrArg Z.base.app (red.symm.trans he)
  rw [gate_base,gate_base] at low
  obtain ⟨c,hc,hL,hX,data⟩ := hp _ low
  obtain ⟨y',hy',str,hcl⟩ := CabinLaw.restore y hc
  obtain ⟨j,ej⟩ := remark (data.symm.trans (congrArg Badge.data hy'.symm))
  have ticket : gate X a.b (op j • d) = gate X a.b e := by
    rw [← gate_smul,ej,hy',gate_act_still _ _ _ _ _ hX]
    exact gate_map le (red.symm.trans he)
  refine ⟨j⁻¹ • y', op j • d, ?_, ?_, ?_, (window_gate ex ticket).mpr, sat_gate ex ticket⟩
  · intro z hz
    change Agrees _ y'.data _
    exact (hcl L hL s).trans (h z hz)
  · rw [Framed.pilot_smul,Pilot.smul_badge,← ej,inv_smul_smul]
  · rw [Framed.strings_smul,watch.smul,str,op_inv,inv_smul_smul,price]

lemma Quote.dry (h : Quote Z s L g x p) (setup : SetUp a Z L)
    (watch : Watches b T L s t N g)
    (e : D.Stone) (he : Z.space.map F.red x = gate Z a.b e)
    (dry : e ∉ a.sat) : p = 0 := by
  obtain ⟨y,d,-,hy,rfl,-,hd⟩ := h.reset setup watch e he
  by_contra pos
  obtain ⟨j,hj,w⟩ := watch.support y d pos
  refine dry (hd ⟨j,?_,w⟩)
  rw [Framed.pilot_smul,Pilot.smul_badge,hy] at hj
  obtain ⟨c,hc,e'⟩ := Badge.exists_act hj.symm
  exact a.b.stabilizer.inv_mem_iff.mp ⟨c,hc,e'.symm⟩

lemma Quote.wet (h : Quote Z s L g x p) (setup : SetUp a Z L)
    (watch : Watches b T L s t N g)
    (e : D.Stone) (he : Z.space.map F.red x = gate Z a.b e)
    (wet : e ∈ a.window)
    (u : b.I F.ring) (z : R.meadow S.Rung F.ring) (hu)
    (red : (R.meadow S.Rung).map F.red z = zero S)
    (time : core.proj R.p _ (b.time.app u) = (t : F.ring))
    (draw : Z.base.app x = (S.forget le_top).app (b.draw.app (u,z))) :
    p = a.poly F.naturalEnv ⟨(b.time.app u,z),hu⟩ := by
  obtain ⟨y,d,h',hy,rfl,hd,-⟩ := h.reset setup watch e he
  exact watch.agrees y d u z hu (hd wet) red time hy (h' _ draw.symm)

end
open _root_.CategoryTheory

lemma spot_map {M P : Space R.k} (f : M ⟶ P) (x : M R.home) :
    ptMap f (spot x) = spot (f.app x) := by
  rw [spot,← bpt_comp, Category.assoc,ofPoint_comp]; rfl

lemma shade_act (b₀ : Badge S R.home) (m : ℕ) (y : S.atlas m R.home)
    {c : S.Actor m R.home} (hc : c.Fits 0) :
    spot y ∈ b₀.shade m ↔ spot (hc.act y) ∈ b₀.shade m := by
  have h := (S.gd m).stable_hull {spot (b₀.low m)} (spot ⟨y,c,hc⟩)
  erw [spot_map,spot_map] at h
  exact h

def Shaded (a : Axle D S) (Z : Screen D S) (x : Z.space F.ring) : Prop :=
  spot (Z.base.app (Z.space.map F.red x)) ∈ a.b.shade Z.level

lemma shaded_gate (x : Z.space F.ring) (d : D.Stone)
    (h : Z.space.map F.red x = gate Z a.b d) : Shaded a Z x := by
  rw [Shaded,h,gate_base]
  exact (S.gd _).subset_hull (Set.mem_singleton _)

lemma shade_step (q : S.inputs F.ring) (zero : S.inputs.map F.red q = 0)
    (α ha hq) :
    Shaded a Z (Z.lift q α x ha hq) ↔ Shaded a Z x := by
  have hc : (Actor.map F.red α).Fits 0 := zero ▸ ha.map F.red
  unfold Shaded
  rw [Z.map_lift,Z.base_lift,Actor.Fits.act_congr (ha' := hc) _ zero]
  exact (shade_act a.b Z.level _ hc).symm

lemma Quote.shaded (h : Quote Z s L g x p)
    (watch : Watches b T L s t N g)
    (pos : p ≠ 0) : Shaded a Z x := by
  obtain ⟨y,d,-,hy,rfl⟩ := h
  obtain ⟨j,hj,-⟩ := watch.support y d pos
  rw [Framed.pilot_smul,Pilot.smul_badge] at hj
  obtain ⟨c,hc,e⟩ := Badge.exists_act hj.symm
  rw [Shaded,hy,gate_base]
  change spot ((j⁻¹ • y.pilot.badge).low Z.level) ∈ _
  rw [← e,Badge.low_act]
  apply (shade_act a.b Z.level _ (hc.lower _)).mp
  exact (S.gd _).subset_hull (Set.mem_singleton _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
