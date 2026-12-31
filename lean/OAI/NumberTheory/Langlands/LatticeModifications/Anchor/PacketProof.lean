module

public import OAI.NumberTheory.Langlands.LatticeModifications.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.Offers
import OAI.NumberTheory.Langlands.LatticeModifications.AnchorSmoke
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.UFrame.Diagonal

/-!
# Packet test from the paired-grid inclusions
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
open Filter
open scoped Ac
namespace Anchor

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {a : S.QuakeShape}
variable {b : Banner l a} {g : Stage R p I} {r : Station I l (fun _ => a)}
  {X Y A : Badges}

namespace Parcel
open _root_.Topology
variable {P : Printer b g r X Y}
local notation "x₀" => g.cap r X
local notation "y₀" => g.cap r Y
local notation "Z₀" => Aerial.rawProduct (Capsule.aerial x₀) (Capsule.aerial y₀)

variable {p₀ : Portico S} {j δ ε η B : ℝ} {i : I}

def Fit (g : Stage R p I) (A : Badges) {z} (f : Fleck r.v z)
    (i : I) (B D : ℝ) (L : Finset (r.poses A i)) : Prop :=
  g.Pays r A B i L.card ∧ ∀ x ∈ L, x ∈ r.spot A f i D

lemma Fit.mono {z} {f : Fleck r.v z} {B D : ℝ} {L}
    (h : Fit g A f i B D L) {B'} (le : B ≤ B') :
    Fit g A f i B' D L :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right le ((g.cap r A).unit_pos i).le),h.2⟩

lemma Fit.array {z} {f : Fleck r.v z} {B D : ℝ} {L}
    (h : Fit g A f i B D L) (W : ℝ) :
    ∃ x : Fin L.card → r.poses A i, (∀ k, x k ∈ r.spot A f i D) ∧
      g.pool r A W x = (g.cap r A).plate W L := by
  let e := L.equivFin
  refine ⟨fun k => e.symm k,fun k => h.2 _ (e.symm k).2,?_⟩
  unfold Stage.pool Capsule.plate
  refine le_antisymm (Finset.sup_le fun k _ => Finset.le_sup (f := fun t =>
    genRed W ((g.cap r A).cut i t)) (e.symm k).2)
    (Finset.sup_le ?_)
  intro x hx
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (e ⟨x,hx⟩)))
  simp

lemma array_fit {z} {f : Fleck r.v z} {B D : ℝ}
    {n : ℕ} (pays : g.Pays r A B i n)
    {x : Fin n → r.poses A i} (h : ∀ k, x k ∈ r.spot A f i D) (W : ℝ) :
    ∃ L, Fit g A f i B D L ∧ g.pool r A W x = (g.cap r A).plate W L := by
  classical
  refine ⟨Finset.univ.image x,⟨?_,?_⟩,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ ((g.cap r A).mass_pos i).le) pays
    have card : (Finset.univ.image x).card ≤ n := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := x))
    exact_mod_cast card
  · simpa using h
  · rw [Capsule.plate,Finset.sup_image]
    rfl

variable (z : g.PairCuts r X Y)

lemma covers (W : ℝ) :
    Covers b g r X Y z p₀ j δ η B i W ↔
      ∀ c : b.Centers r.v, b.Near (r.v i) δ (c i) →
      ∀ L M, Fit g X (b.left p₀ c) i B (W/j) L →
        Fit g Y (b.right p₀ c) i B (W/j) M →
        (x₀).plateGap (y₀) z W L M / (W * g.fee r X Y i) ≤ η := by
  have pos : 0 < g.fee r X Y i := (Z₀).unit_pos i
  simp_rw [← div_div _ W (g.fee r X Y i), div_le_iff₀ pos]
  constructor
  · intro h c hc L M hx hy
    obtain ⟨x,xi,ex⟩ := hx.array W
    obtain ⟨y,yi,ey⟩ := hy.array W
    erw [Capsule.plateGap, ← ex, ← ey]
    exact h c hc _ _ hx.1 hy.1 x y xi yi
  · intro h c hc _ _ px py x y xi yi
    obtain ⟨L,hx,ex⟩ := array_fit px xi W
    obtain ⟨M,hy,ey⟩ := array_fit py yi W
    rw [Stage.loss,ex,ey]
    exact h c hc L M hx hy

variable [Serre.Available.{0}] {U : UFrame I}

local notation "E₀" => Aerial.rawPair (Capsule.aerial x₀) (Capsule.aerial y₀)

lemma coupon (s : P.Offers U) (read : b.Reads p₀) {c} (near : b.Nears U c)
    (q : Fare) :
    (s.red read near).coupon (s.blue read near) E₀ q = P.ticket p₀ q c :=
  Aerial.rawPair_top ..

variable [∀ i, StarTensor (g.C i)] [∀ i, WindowTensor (g.C i)]
   [∀ i, Subsingleton (Eval (g.C i))] [U.CI]

lemma soot_le (s : P.Offers U) (read : b.Reads p₀) {c} (near : b.Nears U c)
    {v : Viewport U} (f : Fire v b.j) (heat : f.heat = 1)
    {G} (grid : GridSet f.j b.j G)
    (kept : ∀ q ∈ G, ∀ᶠ i in U.f, gap (P.ticket p₀ q c i) (z i) ≤ η * g.fee r X Y i) :
    (s.red read near).soot (s.blue read near) f z ≤ G.card * η := by
  unfold Coal.soot
  refine ((Z₀).smoke_mono v z (Coal.spark_le _ _ f _ grid)).trans ?_
  refine ((Z₀).smoke_many v z _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => η) ?_).trans (by simp)
  intro q hq
  obtain ⟨hx,hy,_⟩ := grid.1 q hq
  refine le_of_tendsto ((Z₀).smoke_tube v z (Coal.coupon_rate _ _ E₀ (f.up hx) (f.up hy)) _) ?_
  rw [coupon s read near, heat]
  filter_upwards [kept q hq] with i hi
  rw [mul_one]
  refine (div_le_iff₀ (((Z₀).sound v).scale_pos i)).mpr ?_
  refine ((genRedMono _ _).gap_le _ _).trans ?_
  change max (v.width i) 0 * _ ≤ η * (v.width i * g.fee r X Y i)
  rw [max_eq_left (v.width_pos i).le,mul_left_comm η]
  exact mul_le_mul_of_nonneg_left hi (v.width_pos i).le

lemma packed (s : P.Offers U) (read : b.Reads p₀)
    (hj : j ∈ Set.Ioo 0 b.j) (hd : 0 < δ) {G} (grid : GridSet j b.j G)
    (lt : G.card * η < ε) (kept : ∀ q ∈ G, P.Kept U z p₀ q δ η) :
    Packed b g r X Y U z p₀ j δ ε := by
  intro B _
  suffices h : ∀ᶠ i in U.f, ∀ W : Set.Ici (1:ℝ), Covers b g r X Y z p₀ j δ ε B i W from
    h.mono fun i hi W hW => hi ⟨W,hW⟩
  apply U.eventually_forall.mpr
  intro W
  let v := Viewport.ofWidth U (fun i => (W i).1) (fun i => zero_lt_one.trans_le (W i).2)
  simp_rw [covers]
  by_contra bad
  have bad := Ultrafilter.eventually_not.mpr bad
  push Not at bad
  obtain ⟨C,hC⟩ := U.eventually_exists.mp bad
  obtain ⟨L,hL⟩ := U.eventually_exists.mp (hC.mono fun _ h => h.2)
  obtain ⟨M,hM⟩ := U.eventually_exists.mp hL
  let c : b.Centers r.v := fun i => C i i
  have cc : ∀ᶠ i in U.f, b.Near (r.v i) δ (c i) := hC.mono fun _ h => h.1
  have near : b.Nears U c := ⟨δ,hd,cc⟩
  have vm : v.Macro := ⟨1,one_pos,Eventually.of_forall fun i => (W i).2⟩
  let f : Fire v b.j := ⟨j⁻¹,j,vm,inv_pos.mpr hj.1,hj⟩
  have heat : f.heat = 1 := mul_inv_cancel₀ hj.1.ne'
  have okX : (x₀).ListOK U ((s.red read near).field f) L := by
    refine ⟨⟨B,hM.mono fun _ h => h.1.1⟩,?_⟩
    filter_upwards [hM] with i hi x hx
    have k := hi.1.2 x hx
    rw [div_eq_mul_inv] at k
    exact k
  have okY : (y₀).ListOK U ((s.blue read near).field f) M := by
    refine ⟨⟨B,hM.mono fun _ h => h.2.1.1⟩,?_⟩
    filter_upwards [hM] with i hi x hx
    have k := hi.2.1.2 x hx
    rw [div_eq_mul_inv] at k
    exact k
  have holds := soot_le z s read near f heat grid fun q h => kept q h c cc
  have ok := Coal.eventually_plate (s.red read near) (s.blue read near) f z okX okY (holds.trans_lt lt)
  rw [heat] at ok
  obtain ⟨i,h,low⟩ := (hM.and ok).exists
  rw [mul_one] at low
  exact (not_lt_of_ge low.le) h.2.2
omit [GenericKit] [Serre.Available] in
lemma long_view {U : UFrame I} [U.CI] (D : I → ℕ → ℝ → Prop)
    (h : ∀ n, ∀ᶠ i in U.f, ∀ᶠ w in atTop, D i n w) :
    ∃ v : Viewport U, v.Macro ∧ ∀ n, ∀ᶠ i in U.f, D i n (v.width i) := by
  obtain ⟨w,hw⟩ := U.saturation (P := fun i n (w : Set.Ici (1:ℝ)) => D i n w)
    (by
      intro s
      have a : ∀ᶠ i in U.f, ∀ n ∈ (s : Set ℕ), ∀ᶠ w in atTop, D i n w :=
        (eventually_all_finite s.finite_toSet).mpr fun n _ => h n
      filter_upwards [a] with i hi
      obtain ⟨w,hw,d⟩ := ((eventually_ge_atTop (1:ℝ)).and
        ((eventually_all_finite s.finite_toSet).mpr hi)).exists
      exact ⟨⟨w,hw⟩,d⟩)
  let v := Viewport.ofWidth U (fun i => w i) (fun i => zero_lt_one.trans_le (w i).2)
  exact ⟨v,⟨1,one_pos,Eventually.of_forall fun i => (w i).2⟩,hw⟩

lemma low (s : P.Offers U) (read : b.Reads p₀)
    {c} (near : b.Nears U c) (cc : ∀ᶠ i in U.f, b.Near (r.v i) δ (c i))
    {v : Viewport U} (f : Fire v b.j) (heat : f.heat = 1)
    (covers_all : ∀ n : ℕ, ∀ᶠ i in U.f,
      Covers b g r X Y z p₀ f.j δ η (n+1) i (v.width i)) :
    (s.red read near).soot (s.blue read near) f z ≤ η := by
  apply Coal.soot_le
  intro L M okX okY
  obtain ⟨k,hk⟩ := okX.card
  obtain ⟨l,hl⟩ := okY.card
  obtain ⟨n,hn⟩ := exists_nat_gt (max k l)
  have nk : k ≤ (n:ℝ)+1 := (le_max_left ..).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))
  have nl : l ≤ (n:ℝ)+1 := (le_max_right ..).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))
  filter_upwards [cc,hk,hl,okX.sub,okY.sub,covers_all n] with i hc k' l' u w co
  rw [heat,mul_one]
  have cv := (covers z (v.width i)).mp co c hc (L i) (M i)
  have wd : v.width i / f.j = v.width i * f.d := by
    rw [div_eq_iff f.mem.1.ne',mul_assoc, mul_comm f.d]
    unfold Fire.heat at heat
    rw [heat,mul_one]
  rw [wd] at cv
  apply cv
  · apply Fit.mono _ nk
    exact ⟨k',u⟩
  · apply Fit.mono _ nl
    exact ⟨l',w⟩

lemma of_packed (s : P.Offers U) (read : b.Reads p₀)
    (hj : j ∈ Set.Ioo 0 b.j) (hd : 0 < δ) {q : Fare} (fit : q.Fits j)
    (lt : η < ε * (1 - (q.1+q.2) / j))
    (long : PackedLong b g r X Y U z p₀ j δ η) :
    P.Kept U z p₀ q δ ε := by
  intro c cc
  by_contra bad
  have bad := Ultrafilter.eventually_not.mpr bad
  let h := 1 - (q.1 + q.2) / j
  have hp : 0 < h := sub_pos.mpr ((div_lt_one hj.1).mpr fit.2.2)
  let ticket := P.ticket p₀ q c
  have far : ∀ᶠ i in U.f, ∀ᶠ W in atTop,
      ε * h ≤ gap (genRed (W*h) (ticket i)) (genRed _ (z i)) / (W * g.fee r X Y i) := by
    filter_upwards [bad] with i hi
    have tall : Tendsto (fun W => W*h) atTop atTop :=
      tendsto_id.atTop_mul_const hp
    have gap := (tendsto_gap_genRed (ticket i) (z i)).comp tall
    filter_upwards [gap.eventually (lt_mem_nhds (lt_of_not_ge hi)),
      eventually_gt_atTop 0] with W hW pos
    dsimp only [Function.comp_apply] at hW
    apply (le_div_iff₀ (mul_pos pos ((Z₀).unit_pos i))).mpr
    exact (show ε*h * (W*(Z₀).unit i) = ε * (Z₀).unit i * (W*h) by ring).trans_le
      ((lt_div_iff₀ (mul_pos pos hp)).mp hW).le
  obtain ⟨v,vm,w⟩ := long_view (U := U)
    (fun i n W => Covers b g r X Y z p₀ j δ η (n+1) i W ∧
      ε * h ≤ gap (genRed (W*h) (ticket i)) (genRed _ (z i)) / (W * g.fee r X Y i))
    (fun n => (long (n+1) (by positivity)).mp
      (far.mono fun _ h₁ h₂ => h₂.and h₁))
  let f : Fire v b.j := ⟨j⁻¹,j,vm,inv_pos.mpr hj.1,hj⟩
  have heat : f.heat = 1 := mul_inv_cancel₀ hj.1.ne'
  have near : b.Nears U c := ⟨δ,hd,cc⟩
  have bound := low z s read near cc f heat fun n => (w n).mono fun _ e => e.1
  have le : h ≤ (f.j-q.1-q.2)*f.d := by
    change 1 - _ / j ≤ (j-q.1-q.2)*j⁻¹
    rw [div_eq_mul_inv,sub_mul,sub_mul,mul_inv_cancel₀ hj.1.ne',add_mul,sub_add_eq_sub_sub]
  have small := (s.red read near).coupon_le (s.blue read near) f E₀ fit le
  apply not_lt_of_ge _ lt
  refine le_trans ?_ (((Z₀).smoke_mono v z small).trans bound)
  refine ge_of_tendsto ((Z₀).smoke_tube v z
    (Coal.coupon_rate (s.red read near) (s.blue read near) E₀
      (fit.mono hj.2.le).left (fit.mono hj.2.le).right) h) ?_
  rw [coupon s read near]
  exact (w 0).mono fun _ e => e.2

end Parcel

public theorem packetOfOffers [Serre.Available.{0}]
    [∀ i, StarTensor (g.C i)] [∀ i, WindowTensor (g.C i)]
    [∀ i, Subsingleton (Eval (g.C i))]
    {P : Printer b g r X Y} {U : UFrame I} [U.CI] (s : P.Offers U) : P.PacketLaw U where
  of_packed := fun z _ read => Parcel.of_packed z s read
  packed := fun z _ read => Parcel.packed z s read

public theorem packetTheorem [Serre.Available.{0}] : PacketTheorem :=
  fun s => packetOfOffers s.offers

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
