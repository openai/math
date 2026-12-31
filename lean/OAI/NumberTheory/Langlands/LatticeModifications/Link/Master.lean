module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.RadioPost
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Choir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom
import Mathlib.Analysis.SpecificLimits.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Link.Tower

@[expose] public noncomputable section

/-!
## MapScale — Map scale on the rulers

First choose the dust clearance units. Then the depth D is
sufficiently large if there is room in these units at each speed
gap. Shrinking u as needed, we can play through all depths.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open Wall Shape Filter _root_.Topology

variable {R : Roster} {S : Shape R} (f : Fan S)

/-- Decide with u scaled out. -/
structure MapScale (d c m : ℝ) : Prop where
  margin : 0 ≤ m
  entrance : -d < -12
  depth : c ≤ d
  below : Depths.const m ≤ f.depths (d + (-12))
  flow (j) : Flows (f.depths (d + (-12))) (f.speed j * (d+c) + m) j

lemma affine_gap {a b : ℝ} (h : a < b) (c e : ℝ) :
    ∀ᶠ d in atTop, a*d + c ≤ b*d + e := by
  filter_upwards [eventually_ge_atTop ((c-e)/(b-a))] with d hd
  rw [div_le_iff₀ (sub_pos.mpr h)] at hd
  linarith only [hd]

lemma fan_mul (d u) (i j) : f.depths (d*u) i j = f.depths d i j * u := by
  unfold Fan.depths; ring

lemma fan_plus (d u) (i j) :
    f.depths (d+u) i j = f.depths 1 i j * d + f.depths 1 i j * u := by
  unfold Fan.depths; ring

lemma mapScale (c) {m} (h : 0 ≤ m) : ∀ᶠ d in atTop, MapScale f d c m := by
  have below : ∀ᶠ d in atTop, Depths.const m ≤ f.depths (d + (-12)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    simpa only [fan_plus,Depths.const_apply,zero_mul,zero_add] using
      affine_gap ((f.depths_native zero_lt_one i).pos j) m (f.depths 1 i j * -12)
  have flow : ∀ᶠ d in atTop, ∀ j, Flows (f.depths (d + (-12))) (f.speed j * (d+c) + m) j := by
    refine eventually_all.mpr ?_
    rintro ⟨i,j|j⟩
    · let w := f.speed ⟨i,.inl j⟩
      have eq : f.depths 1 i (.inl j.succ) = w :=
        (f.depths_out 1 ⟨i,.inl j⟩).trans (mul_one _)
      have k := (f.depths_fast zero_lt_one i).faster j
      rw [eq] at k
      simpa only [Flows,fan_plus,mul_add,add_assoc] using
        affine_gap k (w*c+m) (f.depths 1 i (.inl j.castSucc) * -12)
    · exact Eventually.of_forall fun _ => trivial
  filter_upwards [eventually_gt_atTop 12,eventually_ge_atTop c,below,flow]
    with d high hd low fl using ⟨h,neg_lt_neg high,hd,low,fl⟩

variable {f} {J C I : Type} {D : Dialect J C S.Panel I}

lemma MapScale.ruler {L} (h : MapScale f D.D D.clearance (L * D.j)) :
    ∀ᶠ u in 𝓝[>] 0, D.Ruler f u (L * (D.j * u)) (1/4) := by
  have low (a : ℝ) : ∀ᶠ u in 𝓝[>] 0, a*u ≤ 1/4 :=
    (continuous_const.mul continuous_id').continuousWithinAt (ge_mem_nhds (by norm_num))
  have room : ∀ᶠ u in 𝓝[>] 0,
      D.range f u D.clearance ≤ Depths.const (1/4-L*D.j*u) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    simpa only [Dialect.range,Depths.const_apply,fan_mul,le_sub_iff_add_le,← add_mul]
      using low (f.depths (D.D+D.clearance) i j+L*D.j)
  filter_upwards [room,self_mem_nhdsWithin,low (L*D.j)] with u high pu hi
  change 0 < u at pu
  rw [← mul_assoc]
  refine ⟨mul_nonneg h.margin pu.le,hi,by norm_num,pu,h.entrance,h.depth,?_,high,?_⟩
  · intro i j
    rw [Dialect.range,fan_mul]
    exact mul_le_mul_of_nonneg_right (h.below i j) pu.le
  · intro j
    rw [Dialect.range,Dialect.range,outlet,f.depths_out _ j,← mul_assoc,← add_mul]
    rcases j with ⟨i,j|j⟩
    · rw [Flows,fan_mul]
      exact mul_le_mul_of_nonneg_right (h.flow ⟨i,.inl j⟩) pu.le
    · trivial

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Setlist — Writing a set list

Program parameters, before choosing the currency u (or the
actual apron stripes, the years, etc). In particular:

* depth D arbitrarily large;
* T, precisions, tax;
* number of chunks very large to redeem a small burner slope under
  the well and to ease reservations;
* small tie shifts;
* discount scale κ.

All of these are fixed as u varies.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Insertion Filter _root_.Topology Till

variable {R : Roster} {S : Shape R} {J C I M : Type} {Z : Type*}
    [LinearOrder I] [Fintype I] [Nonempty I]
    [Fintype J] [Fintype C]

/--
`f`: depth speeds. `m`: forest.
`L`: dust tuning constant. `P`: inspection multiplier.
`g`: well amplitude. `c`: stiffness.
`ζ`: threshold relative to u.
`price`: per-depth cap.
-/
structure Setlist (D : Dialect J C S.Panel I) (f : Fan S)
    (m : Bean Z (Option S.Panel) I)
    (L P g c ζ price : ℝ) : Prop where
  fit : D.Fit
  peak : D.peak D.float D.weight ≤ price * (D.D-1)
  stiff : ∃ γ, D.Bearing f P c g γ
  box : 12 / D.a < D.D
  pos : 0 < ζ
  starts : ∀ᶠ u in 𝓝[>] 0, Cash u →
    D.Clean m P u ∧ Threshold g u D.shoulder (ζ*u) ∧
    D.Ruler f u (L * (D.j * u)) (1/4)

namespace Setlist

private lemma tune {g a} (gp : 0 < g) (ap : 0 < a) :
    ∃ ζ > 0, ∀ᶠ u in 𝓝[>] 0, Threshold g u a (ζ*u) := by
  have pos := lt_min zero_lt_one (div_pos ap gp)
  refine ⟨_,pos,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
      with u (p : 0 < u) k
  exact ⟨mul_pos pos p, mul_le_of_le_one_left p.le (min_le_left ..),k,gp,
    by rw [mul_div_cancel_right₀ _ p.ne']; exact (le_div_iff₀' gp).mp (min_le_right ..)⟩

variable {f : Fan S} {s : Simplex S.Panel} {d : ℕ}
    {m : Bean Z (Option S.Panel) I}
    {price depth L P g c : ℝ}

private def Allows (f : Fan S) (s : Simplex S.Panel) (price L depth : ℝ) : Prop :=
  20 ≤ depth ∧
  MapScale f depth (12/s.a+1) (L*s.j) ∧
  (∀ j, 1 ≤ f.speed j * (depth-1)) ∧
  depth*s.due + 5*s.j < price*(depth-1)

private lemma eventually_allows (gap : s.due < price) (l : 0 ≤ L) :
    ∀ᶠ depth in atTop, Allows f s price L depth := by
  have bound : ∀ᶠ t in atTop, ∀ j, 1 ≤ f.speed j * (t-1) := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (1/f.speed j + 1)] with t ht
    exact (div_le_iff₀' (fan_pos ..)).mp (le_sub_iff_add_le.mpr ht)
  filter_upwards [eventually_ge_atTop 20, mapScale f (12/s.a+1) (mul_nonneg l s.pos.le),
    bound, affine_gap gap (5*s.j + 1) (-price)] with _ depth scale through bill
  exact ⟨depth,scale,through,by linarith only [bill]⟩

private lemma take_small (h : Allows f s price L depth)
    (d : ℕ) {k} (kp : 0 < k) :
    ∃ n : ℕ, d ≤ n ∧
      (5 * depth * ((n:ℝ)⁻¹ * s.j) + 3 * ((n:ℝ)⁻¹ * s.j) ≤ k) ∧
      depth * (s.due + 5 * d * (n:ℝ)⁻¹ * s.j) + 5 * s.j ≤ price * (depth-1) := by
  have small : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have high {f : ℝ → ℝ} {a} (h : f 0 < a)
      (cont : Continuous f := by fun_prop) :
      ∀ᶠ n : ℕ in atTop, f ((n:ℝ)⁻¹) ≤ a :=
    (cont.continuousAt.tendsto.comp small).eventually (ge_mem_nhds h)
  apply Eventually.exists (f:=atTop)
  refine (eventually_ge_atTop d).and (Eventually.and ?_ ?_)
  · exact high (f:=fun x => 5*depth*(x*s.j)+3*(x*s.j)) (by simpa)
  · exact high (f:=fun x => depth*(s.due+5*d*x*s.j) + 5*s.j) (by simpa using h.2.2.2)

private lemma construct
    (allow : Allows f s price L depth)
    (cd : Cash depth) (ca : Cash s.a) (cj : Cash s.j)
    (cp : 0 < c) (gp : 0 < g) (cg : Cash g)
    (pos : 0 < d) (rank : d + 1 = m.F.r + Fintype.card (Option S.Panel))
    {t : Weft (Option S.Panel) I} {k j} (wt : t.Works m P k j) (low : j ≤ s.j)
    (label : C ≃ Option S.Panel × I) :
    ∃ (n : ℕ) (_ : NeZero n) (D : Dialect (Fin n) C S.Panel I) (ζ : ℝ),
      D.toSimplex = s ∧ D.d = d ∧ D.D = depth ∧ D.T = t.T ∧
      Setlist D f m L P g c ζ price := by
  obtain ⟨u,trial⟩ := wt.trial.exists
  have pp : 0 < P := trial.K_pos.trans trial.prec
  obtain ⟨i,q⟩ := Finite.exists_min (t.T none)
  let γ := min 1 (c * (P * t.T none i))
  have pγ : 0 < γ := lt_min zero_lt_one (mul_pos cp (mul_pos pp (trial.hier.pos ..)))
  obtain ⟨n,hn,gas,bill⟩ := take_small allow d (mul_pos gp pγ)
  have p := Nat.cast_pos (α:=ℝ) |>.mpr (pos.trans_le hn)
  obtain ⟨δ,τ,cut,cδ,pt⟩ := Weft.cut wt.pos (Fin n) label d (inv_pos.mpr p)
  have unit := mul_pos (inv_pos.mpr p) s.pos
  have room : ∀ᶠ a : ℝ in 𝓝[>] 0, 2*a*(d+1) ≤ τ ∧ 2*a ≤ (n:ℝ)⁻¹ * s.j :=
    (Weft.eventually_le (by simpa)).and (Weft.eventually_le (by simpa))
  obtain ⟨κ,pκ,cκ,tiny,size⟩ := exists_cash_scale room
  let D : Dialect (Fin n) C S.Panel I :=
    ⟨t.canvas _ label d (n:ℝ)⁻¹ δ τ,s,depth,κ⟩
  have fit : D.Fit :=
    ⟨cut,pos,pκ,tiny,size,fun _ _ => (wt.upper ..).trans low,
      allow.1,by rw [Fintype.card_fin]; exact hn⟩
  have paid : Fintype.card (Fin n) * D.σ = 1 := by
    rw [Fintype.card_fin]
    exact mul_inv_cancel₀ p.ne'
  have ruler : MapScale f D.D D.clearance (L*D.j) := allow.2.1
  obtain ⟨ζ,posζ,threshold⟩ := tune gp (show 0 < D.shoulder from
    mul_pos (lt_of_lt_of_le (by norm_num) fit.depth) unit)
  refine ⟨n,⟨(pos.trans_le hn).ne'⟩,D,ζ,rfl,rfl,rfl,rfl,
    fit,(D.peak_le fit paid).trans bill, ?_,
    lt_of_lt_of_le (lt_add_one _) ruler.depth,posζ,?_⟩
  · exact ⟨γ, cp.le, fun i' => (min_le_right ..).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q i') pp.le) cp.le),
      fun j => (min_le_left ..).trans (allow.2.2.1 j),min_le_left ..,gp.le,cg,gas⟩
  · filter_upwards [wt.trial,threshold,ruler.ruler] with u trial h r hu
    exact ⟨⟨fit,⟨ca,cj,wt.cash,(Cash.nat n).inv,cδ,cκ,cd⟩,paid,hu,trial,rank⟩,h,r⟩

lemma make [Finite M]
    (gap : s.due < price) (l : 0 ≤ L)
    (ca : Cash s.a) (cj : Cash s.j)
    (cp : 0 < c) (gp : 0 < g) (cg : Cash g)
    (pos : 0 < d) (rank : d + 1 = m.F.r + Fintype.card (Option S.Panel))
    (big : 1 ≤ m.K)
    {χ : Option S.Panel → M → ℝ} (lo : ∀ j, 0 < χ none j)
    {score : I → ℝ} (anti : StrictAnti score)
    {G E : ℝ} (guard : 0 < G) (N : ℝ) (e : 0 < E)
    (label : C ≃ Option S.Panel × I) :
    ∀ᶠ depth in atTop, Cash depth → ∀ᶠ P in atTop,
      ∃ (n : ℕ) (_ : NeZero n) (D : Dialect (Fin n) C S.Panel I) (ζ : ℝ) (rate : I → ℝ),
        D.toSimplex = s ∧ D.d = d ∧ D.D = depth ∧
        Setlist D f m L P g c ζ price ∧
        Lenient m D.T χ score rate G N E P := by
  filter_upwards [eventually_allows (f:=f) gap l] with t ok cash
  filter_upwards [scales_lenient m big lo anti guard N e s.pos] with P q
  obtain ⟨_,rate,_,_,wt,low,lev⟩ := q
  obtain ⟨n,p,D,ζ,simp_,dim,dep,T,list⟩ := construct ok cash ca cj cp gp cg pos rank wt low label
  rw [← T] at lev
  exact ⟨n,p,D,ζ,rate,simp_,dim,dep,list,lev⟩

end Setlist
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Master — Master disc

Given the well slope and stiffness, choir and its working lace.
Choose a pitched program (and Wax template) with all parameters
except currency. At every sufficiently small currency, this Wax
is programmable.
-/

/-!
### Playing license

Given working lace and pre-set simplex. The polynomial tables
on displacement cones prepare all licenses, before choosing
the depth/Dialect. We just have to ensure enough separation in
the parameters, in terms of a constant L of the license, and
enough pricing precision.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Wax

open AG Space _root_.CategoryTheory Wall Filter Insertion

variable {R : Roster} {S : Shape R} {O : Layer S} [IsIso O.forget]
    {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {I : Type} [LinearOrder I]

local notation "V" => Option S.Panel
local notation "X" => w.sailModel O h

def License (s : Simplex S.Panel) (m : Bean (X).farm.param.Touch (Option S.Panel) I)
    (t : Tables O (Option S.Panel) I) (L P : ℝ) : Prop :=
  ∀ {J C : Type} [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]
    {D : Dialect J C S.Panel I} {u : ℝ},
    D.toSimplex = s → D.Clean m P u → 12 / D.a < D.D →
    D.Ruler f u (L*(D.j*u)) (1/4) →
    let v : Wax w h D := ⟨m,P,u,t⟩
    v.Ready ∧ v.Playful (L * (D.j * u))

lemma license [NeZero O.level] [Finite I] [ChartDimAPI R.k] [MeadowQP R.toGround]
    [TablesLaw S] [HarnessLaw S]
    (s : Simplex S.Panel)
    (season : (X).Season S.sailDim)
    {l : Lace (X).special.gd V I}
    (valid : l.Valid) (p : S.Panel → ℝ)
    (pos : ∀ v j, 0 < s.slope f.speed v j)
    (rat : ∀ v j, Till.Cash (s.slope f.speed v j))
    (bill : ∀ v, l.horiz v = w.billS O h p (s.slope f.speed v))
    {m : Loom (X).farm V I} {r a} (works : m.Works l r a) :
    ∃ t L, 0 ≤ L ∧ ∀ᶠ P in atTop, License s m.toBean t L P := by
  obtain ⟨t,q,c,reads⟩ := TablesLaw.sew inferInstance w h season l valid p _ pos rat bill
  obtain ⟨L,tune,lo⟩ := ((t.tuned reads.toCash).and (eventually_ge_atTop 0)).exists
  refine ⟨t,L,lo, (Fret.all works.toInspects reads.fret).mono ?_⟩
  intro P catch_ J C _ _ _ _ _ D u simp_ clean box ruler v
  subst s
  exact ⟨⟨clean,works.toLaw,reads.decodes works.toLaw clean box catch_⟩,
    v.drive (fun b i =>
      ⟨_,_,fun z => works.eval z b i, fun g => (works.etched b i).pure.keeps.val g⟩),
    reads.dust (v:=v) works.toLaw clean catch_ lo tune, ruler⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Wax

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall FieldSetup Scope Quake _root_.CategoryTheory Insertion Till AG Space Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {h : Neutral l.perm (a.profile false).word}
    {ι : Type} {T : Tiara a ι}
    {O : Layer (a.one false h)}
    {f : Fan (a.one false h)} {w : f.Wrap} {h₁ : (1:ℕ∞) ≤ O.level}
    {I : Type}

local notation "X" => w.sailModel O h₁
local notation "V" => Option (Pin h)

def Staffing.fees [Fintype ι] (U : Staffing h T) := extent h T U.y

lemma Staffing.agree (U : Staffing h T) (ht : TracksSpeed U.w f) : U.tempo = f.speed :=
  funext fun _ => (ht.speed _).symm

structure Master (U : Staffing h T)
    (m : Bean (X).farm.param.Touch (Option (Pin h)) I)
    (b : ℕ) (J C : Type) where
  D : Dialect J C (Pin h) I
  q : Pitch U D b
  P : ℝ
  t : Tables O V I
  ζ : ℝ

variable {U : Staffing h T} {J C : Type}
    {m : Bean (w.sailModel O h₁).farm.param.Touch (Option (Pin h)) I} {b : ℕ}

namespace Master

def wax (M : Master U m b J C) (u : ℝ) : Wax w h₁ M.D :=
  ⟨m,M.P,u,M.t⟩

variable [Fintype ι] [LinearOrder I] [IsIso O.forget]
    [LinearOrder J] [Fintype J] [LinearOrder C] [Fintype C] [Nonempty C]

structure On (M : Master U m b J C) (N : ℕ) (g u : ℝ) : Prop where
  plays : ∃ E, Broadcast (M.wax u) M.q N E
  playful : ∃ r, (M.wax u).Playful r
  threshold : Threshold g u M.D.shoulder (M.ζ*u)

structure Clear (M : Master U m b J C) (N : ℕ) (price g c : ℝ) : Prop where
  fit : M.D.Fit
  simp_ : M.D.toSimplex = U.s
  unit : Fintype.card J * M.D.σ = 1
  rate (i) : 0 < M.q.rate i
  speed : TracksSpeed U.w f
  peak : M.D.peak M.D.float M.D.weight ≤ price * (M.D.D-1)
  bearing : ∃ γ, M.D.Bearing f M.P c g γ
  pos : 0 < M.ζ
  starts : ∀ᶠ u in 𝓝[>] 0, Cash u → M.On N g u

variable {price c g : ℝ} {N : ℕ}

lemma clear (M : Master U m b J C)
    {L E} (list : Setlist M.D f m L M.P g c M.ζ price)
    (lic : Wax.License (h:=h₁) U.s m M.t L M.P)
    (tune : M.q.InTune m E M.P)
    (pay : Payable w h₁ U m M.q.song N E)
    (speed : TracksSpeed U.w f) :
    M.Clear N price g c := by
  refine ⟨list.fit,tune.simp_,?_,tune.lev.pos,speed,list.peak,list.stiff,list.pos,?_⟩
  · obtain ⟨u,_,hu,val⟩ := exists_cash_scale list.starts
    exact (val hu).1.unit
  filter_upwards [list.starts] with u val cash
  obtain ⟨clean,hτ,r⟩ := val cash
  obtain ⟨ready,play⟩ := lic tune.simp_ clean list.box r
  exact ⟨⟨E,ready,tune,pay,speed⟩,⟨_,play⟩,hτ⟩

lemma choose_master [Fintype I] [Nonempty I]
    (label : C ≃ V × I)
    (speed : TracksSpeed U.w f)
    (ord : Ordered p a false T.hub)
    (span : S.clock.Spans p (a.order false) T.hub U.w)
    (gap : U.s.due < price)
    (ca : Cash U.s.a) (cj : Cash U.s.j)
    (χ : ∀ v i, 0 < U.χ v i)
    (cp : 0 < c) (gp : 0 < g) (cg : Cash g)
    {d : ℕ} (pos : 0 < d) (dim : d+1=m.F.r+Fintype.card V)
    (law : m.Law)
    {rank : T.marks.Ranking b} {song : I → T.marks.Song b}
    (anti : StrictAnti (rank.score ∘ song))
    {K} (kp : 0 < K)
    {E} (ep : 0 < E) (pay : Payable w h₁ U m song N E)
    {L} (lp : 0 ≤ L)
    {t} (lic : ∀ᶠ P in atTop, Wax.License (h:=h₁) U.s m t L P) :
    ∃ (n : ℕ) (_ : NeZero n) (M : Master U m b (Fin n) C),
      M.D.d = d ∧ M.q.rank = rank ∧ M.q.K = K ∧ M.Clear N price g c := by
  have w : ∀ᶠ m in atTop, Duplex.Train T.hub m :=
    (eventually_ge_atTop 1).mp
      ((eventually_all.mpr fun _ => eventually_ge_atTop _).mono fun _ hi h => ⟨h,hi⟩)
  obtain ⟨B,train⟩ := w.exists
  have go := Setlist.make (f:=f) gap lp ca cj cp gp cg pos dim law.big
    (χ none) anti kp (B*K) ep label
  obtain ⟨z,tail⟩ := eventually_atTop.mp
    ((eventually_needle (q:=l.dawn a) ord span 1 K).and go)
  obtain ⟨G,high⟩ := exists_nat_gt z
  obtain ⟨needle,next⟩ := tail _ high.le
  obtain ⟨P,start,n,p,D,ζ,rate,e,size,dep,list,tune⟩ :=
    (lic.and (next (Cash.nat G))).exists
  rw [← dep] at needle
  let M : Master U m b (Fin n) C := ⟨D,⟨song,rank,rate,K,B⟩,P,t,ζ⟩
  exact ⟨n,p,M,size,rfl,rfl,M.clear list start
    ⟨e,needle,train,span.native.pos,tune⟩ pay speed⟩

end Master


variable [LinearOrder I] [Fintype I] [Nonempty I] [Fintype ι] [IsIso O.forget]

namespace Choir.Valid
variable {price c g : ℝ} {N : ℕ}
    {rank : T.marks.Ranking b}
    {choir : Choir T w h₁ b I}
    (valid : choir.Valid U rank N)
    (speed : TracksSpeed U.w f)

include valid speed

omit [Fintype I] [Nonempty I] in
lemma bill :
    ∀ v, choir.lace.horiz v = w.billS O h₁ U.fees (U.s.slope f.speed v) := by
  rw [← U.agree speed]
  exact valid.horiz

lemma records [NeZero O.level]
    [ChartDimAPI (l.roster Unit).k] [MeadowQP (l.roster Unit).toGround]
    [TablesLaw (a.one false h)] [HarnessLaw (a.one false h)]
    (ord : Ordered p a false T.hub)
    (span : S.clock.Spans p (a.order false) T.hub U.w)
    (gap : U.s.due < price)
    (ca : Cash U.s.a) (cj : Cash U.s.j)
    (χ : ∀ v i, 0 < U.χ v i)
    (season : (X).Season (a.one false h).sailDim)
    {loom : Loom (X).farm V I} {r accent}
    (works : loom.Works choir.lace r accent)
    {d : ℕ} (pos : 0 < d) (dim : d+1=loom.F.r+Fintype.card V)
    (cp : 0 < c) (gp : 0 < g) (cg : Cash g)
    {K} (kp : 0 < K) :
    ∃ (J C : Type)
      (_ : LinearOrder J) (_ : Fintype J) (_ : Nonempty J)
      (_ : LinearOrder C) (_ : Fintype C) (_ : Nonempty C)
      (M : Master U loom.toBean b J C),
      M.D.d = d ∧ M.q.rank = rank ∧ M.q.K = K ∧ M.Clear N price g c := by
  have cash (v j) : Cash (U.s.slope f.speed v j) := by
    refine (cj.mul (ca.add ?_)).div (fan_rat f j)
    split
    · exact Cash.one
    · exact Cash.zero
  obtain ⟨t,L,lo,lic⟩ := Wax.license U.s season valid.valid U.fees
    (fun _ _ => U.s.slope_pos _ _ _ (fan_pos ..)) cash (valid.bill speed) works
  obtain ⟨E,ep,pay⟩ := valid.pays works.toInspects
  let label := (Fintype.equivFin (V × I)).symm
  have _ := label.symm.nonempty
  obtain ⟨n,h,out⟩ := Master.choose_master label speed ord span gap ca cj χ cp gp cg pos dim
    works.toLaw valid.anti kp ep pay lo lic
  exact ⟨Fin n,_,_,_,inferInstance,_,_,_,out⟩

end Choir.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Link
