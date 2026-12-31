module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Limit
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.KioskPlus
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Vertical exhaustion

A pointwise coupon theorem for the annual ribbon on the ordinary
marks themselves. No photo specialization or epoch constancy
needed here.

Stagger the yaw and use the two inclusion estimates at any one
Live width; then the continuous annual quotes on that ray show
the vertical coupons have the same images in the limit. Thus the
annual cuts (supposed horizontal vanishing) themselves admit this
exhaustion. See also `Limit.ord` for the resulting pinning up to
the usual rank-gap equivalence.

This alone does not say what the fees mean or what is paid through
the annual coupon machinery. Those are separate credentials needed
for any interpretation at a genuine gallery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

section Bounds

open PIT Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p q : Lamps M}

private lemma unit_pos (s : PIT.Station I) (m : I → Supply.Marker) (i : I) : 0 < s.unit m i :=
  Finset.prod_pos fun _ _ => (s.s i).pos _

/-- On the reduced objects in our criterion these are full directed
rank gaps, not shuttered by any further width cutoff. -/
theorem gap_full {B : Bench} {r s : Lamp B} {u : r.Shade s} (su : u.Sound)
    {X : s.C} (U V : Sb (u.incl X)) :
    r.gap U V = r.factor * len r.C (U.defect V) :=
  Lamp.Shade.cost_of_zero _ (su.kills X) U V

private lemma gap_sub {B : Bench} {r s : Lamp B} {u : r.Shade s} (su : u.Sound)
    {X : s.C} (U V : Sb X) :
    r.gap (u.incl.sub U) (u.incl.sub V) = s.gap U V :=
  su.cost_sub U V

private lemma gap_lift {B : Bench} {r s : Lamp B} {u : r.Shade s} (su : u.Sound)
    {X : B.N} (U V : s.Cut X) :
    r.gap (u.lift U) (u.lift V) = s.gap U V :=
  Lamp.Shade.Reduces.ν_defect su (Lamp.Shade.Matches.reduces su rfl) rfl

private lemma gap_sup_left {B : Bench} (r : Lamp B) {X : r.C} (U V : Sb X) :
    r.gap (U ⊔ V) U = r.gap V U := by
  rw [Lamp.gap_def,Lamp.gap_def,Mor.push_sup]
  have h : U.proj.push U = ⊥ :=
    bot_unique (by rw [Mor.push_le_iff,Mor.pull_bot,U.ker_proj])
  rw [h,bot_sup_eq]

variable {s : PIT.Station I} {u : Shades p q} {t : Scalars q} {x : Qty}

/-- Uniqueness in ordinary mark equivalence. -/
theorem Limit.ord {v : ℕ+ → Plate p} {k k' : Plate q}
    (h : Limit s u t v x k) (h' : Limit s u t v x k')
    (su : u.Sound s) :
    OrdLE s x k k' := by
  intro A m hm
  apply tendsto_order.2
  constructor
  · intro a ha
    exact .of_forall fun i => ha.trans_le
      (div_nonneg ((q i).ν_nonneg _) ((unit_pos s m i).le))
  · intro ε he
    have he' : 0 < ε/3 := by positivity
    obtain ⟨n,an,bn⟩ := ((h A m hm _ he').and (h' A m hm _ he')).exists
    filter_upwards [an,bn,su] with i a b si
    change (q i).gap _ _ / _ < _
    rw [←gap_sub si]
    let V := (slitMap u t i _).push ((v n).cut i (A i))
    refine lt_of_le_of_lt
      ((div_le_div_of_nonneg_right ((p i).gap_triangle _ V _) ((unit_pos s m i).le)).trans ?_)
      (show ε/3+ε/3 < ε by linarith)
    rw [add_div]
    exact add_le_add a.2 b.1

private theorem slit_bound (u : Shades p q) (t : Scalars q) (i : I)
    (su : (u i).Sound) {X} (v l : (p i).Cut X) (k k' : (q i).Cut X)
    {a ε : ℝ} (ha : 0 ≤ a)
    (hi : (p i).gap v ((u i).lift k') / a ≤ ε/2)
    (lo : (p i).gap ((u i).lift k) (v ⊔ l) / a ≤ ε/2)
    (low : (p i).gap l ((u i).lift ⊥) / a ≤ ε/2)
    (count : (q i).gap k' k / a ≤ ε/2) :
    Close (p i) ((slitMap u t i X).push v)
      ((u i).incl.sub (((t i).app _).push k)) a ε := by
  let f := slitMap u t i X
  have cut (z : (q i).Cut X) :
      f.push ((u i).lift z) = (u i).incl.sub (((t i).app _).push z) := by
    dsimp only [f,slitMap]
    rw [Mor.seq_push,su.exact.sub_push]
    have red : ((u i).reduce X).push ((u i).lift z) = (u i).incl.sub z :=
      Lamp.Shade.Matches.reduces su rfl
    rw [red]

  rw [←cut k]
  have add {X : (p i).C} {A B C : Sb X}
      (h₁ : (p i).gap A B / a ≤ ε/2)
      (h₂ : (p i).gap B C / a ≤ ε/2) :
      (p i).gap A C / a ≤ ε := by
    apply (div_le_div_of_nonneg_right ((p i).gap_triangle A B C) ha).trans
    rw [add_div]
    exact (add_le_add h₁ h₂).trans_eq (add_halves ε)
  have contr (A B : (p i).Cut X) :
      (p i).gap (f.push A) (f.push B) / a ≤ (p i).gap A B / a :=
    div_le_div_of_nonneg_right ((p i).gap_push ..) ha
  constructor
  · refine add ((contr ..).trans hi) ?_
    refine (contr ..).trans ?_
    rw [gap_lift su]
    exact count
  · refine add ((contr ..).trans lo) ?_
    rw [Mor.push_sup,gap_sup_left]
    refine le_trans (div_le_div_of_nonneg_right ((p i).gap_anti _ bot_le) ha) ?_
    have van := cut ⊥
    rw [Mor.push_bot,AF.sub_bot] at van
    rw [←van]
    exact (contr ..).trans low

open scoped _root_.Topology

private lemma smaller {P Q : Plate p} {δ : ℝ}
    (g : OrdLE s x P Q) (pos : 0 < δ) :
    OrdLEUpTo s x P Q δ := by
  intro A m hm
  exact Filter.Tendsto.eventually (g A m hm) (ge_mem_nhds pos)

/-- Stagger estimate. Use a pair of nearby horizontal coupons,
the more imposing one below the vertical coupon (after a floor),
and the other capturing the vertical coupon. -/
private theorem limit_of_stagger {k : Plate q} {K L : Plate p} {v : ℕ+ → Plate p}
    (su : u.Sound s)
    (hk : u.Matches s K k)
    (hl : u.Matches s L ⊥)
    (stagger : ∀ ε > 0, ∃ k' K',
      u.Matches s K' k' ∧
      OrdLEUpTo s x k' k ε ∧
      ∀ᶠ n in atTop, OrdLE s x (v n) K' ∧
        ∃ l, OrdLE s x K (v n ⊔ l) ∧ OrdLE s x l L) :
    Limit s u t v x (k.push t) := by
  intro A m hm ε he
  have pos := half_pos he
  obtain ⟨k',K',hk',count,h⟩ := stagger _ pos
  filter_upwards [h] with n hn
  obtain ⟨hi,l,lo,low⟩ := hn
  filter_upwards [count A m hm, smaller hi pos A m hm, smaller lo pos A m hm,
    smaller low pos A m hm, hk, hk', hl, su] with i c a b d k1 k2 k3 si
  refine slit_bound u t i si _ (l.cut i (A i)) _ (k'.cut i (A i))
    (unit_pos s m i).le ?_ ?_ ?_ c
  · rw [←show K'.cut i (A i) = (u i).lift _ from k2 (A i)]
    exact a
  · rw [←show K.cut i (A i) = (u i).lift _ from k1 (A i)]
    exact b
  · rw [←show L.cut i (A i) = (u i).lift ⊥ from k3 (A i)]
    exact d

open XP Lamp.Shade

private lemma gap_difference {B : Bench} (r : Lamp B) {X : r.C} (U V : Sb X)
    (zero : r.τ.app X = 0) (W : Sb X) (b : ℝ) :
    r.gap U V / b =
      r.gap U ((r.τ.app X).push W) / b -
      r.gap V ((r.τ.app X).push W) / b + r.gap V U / b := by
  simp only [Lamp.gap,cost_of_zero _ zero,loss_inf,zero,Mor.zero_push,inf_bot_eq,
    inf_comm V U]
  ring

/-- A strict step-down (except at zero), changing the ordinary
horizontal cuts by arbitrarily little. Same price symmetry
as in horizontal peeling; here we don't need a sequence of steps. -/
private lemma quote_step {a y : ℚ} {d : Duplex q ℚ}
    (flat : Flat s a d) (rates : d.Rates s (head s.F a))
    (quotes : Quotes s a d) (su : u.Sound s) (live : Live s.F a x y)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ z, Live s.F a x z ∧ (z < y ∨ z = 0) ∧
      OrdLEUpTo s x (d.hi z) (d.hi y) δ := by
  obtain ⟨r,ct,quote⟩ := quotes x
  obtain ⟨z,hz,zy,qz⟩ :
      ∃ z, Live s.F a x z ∧ (z < y ∨ z = 0) ∧ r z < δ + r y := by
    rcases live.nonneg.eq_or_lt with eq | lt
    · exact ⟨y,live,.inr eq.symm,lt_add_of_pos_left _ pos⟩
    · have h : ∀ᶠ z in 𝓝[<] y, 0 < z ∧ r z < δ + r y :=
        ((lt_mem_nhds lt).and ((ct.tendsto y).eventually
          (gt_mem_nhds (lt_add_of_pos_left _ pos)))).filter_mono nhdsWithin_le_nhds
      have l : ∀ᶠ z in 𝓝[<] y, z < y := self_mem_nhdsWithin
      obtain ⟨z,zy,p,k⟩ := (l.and h).exists
      exact ⟨z,⟨live.white,p.le,zy.le.trans live.le⟩, .inl zy,k⟩
  refine ⟨z,hz,zy,?_⟩
  have le : z ≤ y := zy.elim le_of_lt (fun e => e ▸ live.nonneg)
  have anti : OrdLE s x (d.hi y) (d.hi z) :=
    rates.anti (flat.zone.symm ▸ live) (flat.zone.symm ▸ hz) (sub_nonneg.mpr le) false
  intro A m hm
  have gap : Tendsto (plateQuote s (d.hi y) (d.hi z) A m) s.U.f (𝓝 0) := anti A m hm
  have Y := quote y live A m hm
  have Z := quote z hz A m hm
  rw [flat.low] at Y Z
  have bound := ((Z.sub Y).add gap).eventually (ge_mem_nhds
    (show r z - r y + 0 < δ by simpa only [add_zero,sub_lt_iff_lt_add] using qz))
  filter_upwards [bound,su] with i hi si
  exact (gap_difference (q i) _ _ (si.zero _) ⊤ _).trans_le hi

private lemma ord_top (P : Plate p) : OrdLE s x P ⊤ := by
  intro A m _
  refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
  change 0 = (p i).ν ((P.cut i (A i)).defect ⊤) / s.unit m i
  rw [cost_of_le (h := le_top),zero_div]

private theorem limit_of_interlock {a y : ℚ} {d : Duplex q ℚ}
    {D : Duplex p ℚ} {v : ℕ+ → ℚ → Bool → Plate p}
    (flat : Flat s a d) (wide : Flat s a D)
    (rates : d.Rates s (head s.F a)) (quotes : Quotes s a d)
    (agree : u.Agrees s D d)
    (live : Live s.F a x y)
    (step : ∀ ε > 0, ∀ᶠ n in atTop,
      Keel.Interlock s (v n) D.cut x (Live s.F a x) ε ∧
      OrdLE s x (v n 0 true) (D.lo y)) :
    Limit s u t (fun n => v n y false) x ((d.hi y).push t) := by
  refine limit_of_stagger (L := D.lo y) agree.sound (agree.cuts y false) ?_ ?_
  · rw [wide.low]
    filter_upwards [agree.sound] with i si A
    change (u i).Matches (((p i).τ.app _).push ⊤) ⊥
    rw [Mor.push_top]
    exact si.matches_deep _

  intro ε pos
  obtain ⟨z,hz,r,e⟩ := quote_step flat rates quotes agree.sound live pos
  refine ⟨_,_,agree.cuts z false,e,?_⟩
  rcases r with lt | rfl
  · filter_upwards [step _ (sub_pos.mpr lt)] with n h
    exact ⟨h.1.enter hz live (le_of_eq (add_sub_cancel ..)), _, h.1.keep live,h.2⟩
  · filter_upwards [step 1 zero_lt_one] with n h
    refine ⟨?_, _,h.1.keep live,h.2⟩
    change OrdLE _ _ _ (D.hi 0)
    rw [wide.zero]
    exact ord_top _

end Bounds

open Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filter Filigree KH XP

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  [Serre.Available.{0}]
  {D : Daylight S} {H' : Legend.Patch l} {h : m.Warranty s l H}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {q : Lander.Shooting h.tape U y}
  {f g : Face} {j : ℕ} {t : Terrain l y}
  {r : I → Ribbon m.outpost S}
  {G : Rise l Unit} {d : District G} {K : Set S.clock.Color}
  {P : Province l} {c : Gallery P}

/-- On the chamber ordinary marks in the Live range, for every slit
and every gallery of depth coupons, the horizontal plate exhausts the
vertical coupons. -/
theorem limit_gallery
    (kiosk : KioskPlus D H' h)
    (shrine : Shrine m.outpost D H')
    (campaign : Campaign d D H' q.d q.T f g j K)
    (paid : d.Paid q.d q.T g j K r)
    (showc : d.Shows H' c)
    (book : q.Booked f)
    (held : Held (o := m.outpost) h.plate q.d q.T t f g q.m (fun _ => q.W))
    {u : ∀ i, (q.lamps i).Shade ((q.run.years i).lamp)}
    (su : ∀ᶠ i in U.f, (u i).Sound) (lit : q.run.Lit)
    {a x z} (ha : a ∈ Set.Ioo 0 (d.rate K)) (live : Live g a x z)
    (slit : Scalars (q.run.years.lamp q.m)) :
    Limit (q.station g) u slit
      (fun n => (q.period H g (P.legend y j) t lit).annual.plate 0 ((z : ℝ) • c.fee n)) x
      ((brow (h.narrow (fun _ => q.W) r) q.m z).push slit) := by
  obtain ⟨holds,fief⟩ := shrine.redeem campaign paid showc
  have vest (n) : Vested D H' q.d q.T f g a (d.site c n) r :=
    ⟨ha.1,_,_,holds,ha.2,fief n⟩
  have pledge := ((kiosk.tranche held).brill (vest 1)).lit.pledge
  let e := q.period H g (P.legend y j) t lit
  let v (n : ℕ+) (z : ℚ) : Bool → Plate q.lamps :=
    fun low => if low then e.annual.lo 0 ((z : ℝ) • c.fee n)
      else e.annual.plate 0 ((z : ℝ) • c.fee n)
  let k := h.narrow (fun _ => q.W) r
  have wide := Torches.wide_flat (U := U) (F := g) (a := a) (m := q.m) k u
  have agree := Torches.wide_agrees k u pledge.flat su
  refine limit_of_interlock (d := k.duo g a q.m) (y := z) (v := v)
    pledge.flat wide pledge.rates pledge.quotes agree live ?_
  intro ε pos
  have pos' : 0 < (ε : ℝ) := by exact_mod_cast pos
  obtain ⟨N,hN⟩ := exists_nat_gt (q.W / ε / c.step)
  filter_upwards [eventually_ge_atTop (⟨N+1,N.succ_pos⟩ : ℕ+)] with n hn
  have ge : N ≤ n.val := (Nat.le_succ _).trans hn
  have dep : q.W ≤ (ε : ℝ) * (d.site c n).D :=
    (div_le_iff₀' pos').mp ((div_le_iff₀ showc.step).mp
      (hN.le.trans (Nat.cast_le.mpr ge)))
  have sails : Sails e (d.site c n).e (v n) := fun _ => ⟨rfl,rfl⟩
  have lock := kiosk.lock book held campaign.host.slots (vest n) su sails dep
  exact ⟨lock.interlock x,(lock.low live).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
