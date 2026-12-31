module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Kitchen

/-!
# Catering a request by the engine service
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Engine Rates Marks Pie

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {p : Nat.Primes} {l : S.Scope p}
    {G : Garland a ss ι} {M : Marks a} {b : ℕ}


namespace Kitchen

variable {A C J : Type}
    {k : Kitchen G M A b} (o : J → k.Order) (mark : C → J × A)

private def orders (q : ℝ) : Orders S.clock ι (J × A) C where
  job x :=
    let r := k.tray x.2
    let e := (o x.1).e x.2
    ⟨r.pan.pair, e.run, r.pan.k, r.tag, r.variant, e.width q⟩
  focus := mark

private def command (p : Nat.Primes) (D : ℕ) (g : Offset S.n F) (u : ℝ) :
    (orders o mark (zoom p D)).Command S.chassis b :=
  fun x => ((o x.1).e x.2).control p D (k.kit x.2) ((k.tray x.2).colors g) u

variable [Fintype A] {L B B' K : ℝ}

private lemma debit (q) (j) (h : (o j).Valid L B) (d) :
    ∑ i, ((orders o mark q).job (j,i)).debit b q d =
      (o j).dose * (o j).use q (G.socket d) := by
  classical
  simp only [Order.use, Tray.resources, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    point_eq, Pi.single_apply, Equiv.apply_eq_iff_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun lane _ => ?_))
  split
  · rw [ite_eq_left (by exact Eq.symm (by assumption)), mul_one, ← h.dose i]
    exact mul_assoc ..
  · rw [ite_eq_right (by exact Ne.symm (by assumption)), mul_zero, mul_zero]


variable [Fintype J] [Fintype C]
    {m : Micro} {w : Stock m}
    {D : ℕ} {F₀ : S.Metar} {H : Set (Offset S.n F)}
    {v : PieSeason}

private structure Terms (l : S.Scope p) (D : ℕ) (L K : ℝ) (F₀ : S.Metar)
    (H : Set (Offset S.n F)) (v : PieSeason) (tag : w.Leaf → ι)
    (dose B' : ℝ) : Prop where
  c : PieSeason.Climate k.tray l b D K F₀ H v m
  k : k.Clean p D L K
  r : Request (zoom p D) L v.B tag o mark dose
  big : K * v.B ≤ B'

variable {o mark} {tag : w.Leaf → ι} {dose : ℝ}
    (t : Terms o mark l D L K F₀ H v tag dose B')
include t

local notation "q" => zoom p D
local notation "ord" => orders o mark q

private lemma Terms.le : v.B ≤ B' :=
  (le_mul_of_one_le_left (zero_le_one.trans t.c.one) t.c.guard).trans t.big

private lemma Terms.amount (c) :
    100 * dose / K ≤ ((ord).job (mark c)).width := by
  have h := t.r.focus c
  have hz := t.r.valid (mark c).1
  rw [← h.amount, ← hz.dose (mark c).2]
  exact (hz.valid _).focus_width t.k.one t.c.big h.run h.full (t.k.fit _)

private lemma Terms.valid : (ord).Valid b q B' tag := by
  have b0 := zero_lt_one.trans_le t.c.one
  have k0 := zero_lt_one.trans_le t.c.guard
  have lp := zero_lt_one.trans_le t.k.one

  have bd j i := ((t.r.valid j).valid i).width_range t.k.one t.c.big
  refine ⟨fun x => (bd x.1 x.2).1, ?_, ?_, t.r.count.trans t.le, ?_⟩
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ ≤ ∑ _i : A, ∑ j, (o j).dose * L :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [← (t.r.valid j).dose i]; exact (bd j i).2
      _ ≤ K * v.B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
          mul_comm _ L, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left t.r.sum (by positivity)).trans
          (mul_le_mul_of_nonneg_right t.k.wide b0.le)
      _ ≤ B' := t.big
  · intro d
    rw [Fintype.sum_prod_type]
    simp_rw [fun j => debit o mark q j (t.r.valid j)]
    rcases le_total 0 (∑ j, (o j).dose * (o j).use q (G.socket d)) with h|h
    · exact (mul_le_mul_of_nonneg_right (add_le_add_right (inv_anti₀ b0 t.le) _) h).trans
        (t.r.capacity _)
    · have := b0.trans_le t.le
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (Finset.sum_nonneg
        fun _ _ => by split; positivity; exact le_rfl)
  · intro c
    have h := t.r.focus c
    refine ⟨h.unary,h.run,le_trans ?_ (t.amount c)⟩
    apply le_trans (inv_anti₀ (mul_pos k0 b0) t.big)
    rw [mul_inv_rev, ← div_eq_mul_inv, ← h.amount]
    gcongr
    linarith [h.big, inv_pos.mpr b0]


variable {g : Offset S.n F} {u : ℝ}

local notation "cmd" => command o mark p D g u

private lemma Terms.proper (hg : g ∈ H) (hu : 0 < u) : (cmd).Proper p K B' v.s u :=
  fun x => ((t.r.valid x.1).valid x.2).plausible
    t.k.one t.c.big (t.k.good _) (t.k.fit _) hu t.c.one t.big (t.c.cooled g hg _).faint

private lemma Terms.range :
    v.B ≤ cap v.s ^ 2 :=
  (le_mul_of_one_le_left (zero_le_one.trans t.c.one) t.c.guard).trans (t.c.room.trans
    (le_self_pow₀ (by nlinarith [t.c.one,t.c.guard,t.c.room]) (by decide)))

variable {X : G.Plates l}

private lemma Terms.safe (hg : g ∈ H) (hu : u ∈ Set.Ioc 0 v.u0)
    (hx : Garland.Mild X F₀ v.s u)
    (ha : ∀ i, (k.tray i).Aligned X g) :
    (cmd).Safe v.R v.s u (Garland.library X) :=
  fun x => (t.c.cooled g hg x.2).safe hu hx (ha x.2)

private lemma Terms.fog (hg : g ∈ H) (hu : u ∈ Set.Ioc 0 v.u0)
    (hx : Garland.Mild X F₀ v.s u) (j i) {s} (hs : 0 < s) (hs' : s ≤ cap v.s ^ 2) :
    Pan.Slice.Fog (k.tray i).pan ((k.tray i).output X)
      (u * (K * (s * ((o j).e i).tax))) := by
  have bound := ((t.r.valid j).valid i).tax
  have k0 := zero_lt_one.trans_le t.c.guard
  intro d hd
  refine (t.c.cooled g hg i).fog hu hx d ⟨hd.1,hd.2.trans ?_⟩
  rw [mul_left_comm K, pow_succ (cap v.s) 2, mul_comm _ u]
  apply mul_le_mul_of_nonneg_left _ hu.1.le
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left bound.2 k0.le).trans t.c.room) hs.le).trans
    (mul_le_mul_of_nonneg_right hs' (by positivity))

private lemma Terms.total (hg : g ∈ H) (hu : u ∈ Set.Ioc 0 v.u0)
    (hx : Garland.Mild X F₀ v.s u)
    {exact z} (h : Read o D K v u X exact z) :
    ∃ s r, s ∈ Set.Icc 1 B' ∧
      (cmd).Good D K v.R (Garland.library X) s r ∧
      (exact = true → s = 1 ∧ (cmd).Exact r) ∧
      (cmd).total q s r = u * z := by
  obtain ⟨s,hs,hs1,f,hf,rfl⟩ := h
  have s0 := zero_lt_one.trans_le hs.1
  choose i cost matchAim bite fare using hf
  choose r quote exact' payout _ using fun j a =>
    (bite j a).eat ((k.tray a).colors g) t.c.loom t.c.big (t.k.good _)
      t.k.one t.c.one (t.k.fit a) ((t.r.valid j).valid a) hu.1 s0
      (t.fog hg hu hx j a s0 (hs.2.trans t.range))
  refine ⟨s, fun x => r x.1 x.2, ⟨hs.1, hs.2.trans t.le⟩, fun x => quote x.1 x.2 _,
    fun flag => ⟨hs1 flag, fun x => exact' _ _ (matchAim _ flag _)⟩, ?_⟩
  simp only [Orders.Command.total, Fintype.sum_prod_type, fare, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => payout j a))


private lemma Terms.test (hg : g ∈ H) (hu : u ∈ Set.Ioc 0 v.u0)
    (hx : Garland.Mild X F₀ v.s u) {top lo hi}
    (h : v.Claim u top lo hi (Read o D K v u X)) :
    (cmd).Test D K v.R B' u top (Garland.library X) lo hi := by
  have err : u / B' ≤ u / v.B :=
    div_le_div_of_nonneg_left hu.1.le (zero_lt_one.trans_le t.c.one) t.le
  constructor
  · refine h.low.imp_right ?_
    rintro ⟨z,hz,hle⟩
    obtain ⟨s,r,hs,g,_,eq⟩ := t.total hg hu hx hz
    exact ⟨s,r,hs,g,by rw [eq]; linarith only [err,hle]⟩
  · refine h.high.imp_right ?_
    rintro ⟨z,hz,hle⟩
    obtain ⟨s,r,hs,g,flag,eq⟩ := t.total hg hu hx hz
    obtain ⟨rfl,hf⟩ := flag rfl
    exact ⟨r,g,hf,by rw [eq]; linarith only [err,hle]⟩

private lemma Terms.tip (hg : g ∈ H) (hu : u ∈ Set.Ioc 0 v.u0)
    (hx : Garland.Mild X F₀ v.s u) (c)
    (h : (o (mark c).1).Sour D K v.s u X (mark c).2) :
    ∃ ρ, ((cmd) (mark c)).Tip D K v.s
      (((ord).job (mark c)).view (Garland.library X)) ρ := by
  obtain ⟨_,_,bite,gap⟩ := h
  have sp : 0 < cap v.s ^ 2 := by positivity
  obtain ⟨ρ,_,_,_,tip⟩ :=
    bite.eat ((k.tray (mark c).2).colors g) t.c.loom t.c.big (t.k.good _)
      t.k.one t.c.one (t.k.fit _) ((t.r.valid _).valid _) hu.1 sp
      (t.fog hg hu hx _ _ sp le_rfl)
  exact ⟨ρ, tip (t.r.focus c).unary gap _ rfl⟩

variable [DecidableEq C]

private lemma Terms.tint {r : Rig S.clock w C}
    (h : r.Layout tag (ord) b q v.R v.s) :
    Garland.Tint tag p b D K dose r := by
  refine ⟨?_, ?_, h.other, ?_, h.fraction⟩
  · rintro ⟨c⟩
    refine ⟨((ord).job (mark c)).dock (Engine.left _), ?_⟩
    intro j hj
    obtain ⟨c',hc⟩ := Option.ne_none_iff_exists'.mp hj
    rw [t.r.same c c']
    exact (h.color j c' hc).1
  · intro j hj
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hj
    exact (h.color j c hc).2
  · intro c
    apply le_trans _ (h.mass c)
    rw [show dose / (K * Fintype.card C) =
        (100*dose/K) / (100 * Fintype.card C) by
      rw [div_mul_eq_div_div, div_mul_eq_div_div _ 100, div_right_comm _ K 100]
      norm_num]
    exact div_le_div_of_nonneg_right (t.amount c) (by positivity)

open EN

private lemma Terms.cater (service : Service S.chassis p b D K v.R B' v.s m) :
    ∃ r, Catered o l D K F₀ H v tag mark dose r := by
  obtain ⟨r,h,del⟩ := service w tag _ t.valid
  refine ⟨r, ⟨fun _ _ => h.fits t.r.few, h.range⟩, t.tint h, ?_⟩
  intro u hu g hg
  obtain ⟨P,W,hd⟩ := del u hu.1 _ (t.proper hg hu.1)
  refine ⟨P,W,hd.fits,?_⟩
  intro X hx ha y lit
  have safe := t.safe hg hu hx ha
  have day j := t.c.dawn u hu.1 (t.c.small _ hu.2) _ _ (hx _) _ _ _
    (h.range j) _ (lit j) _ (h.fit.level_bound j)
  have hy : Reel.Reasonable y (body v.s) := fun j => (day j).1
  have near {K' : LabelKit} {A : RateAtlas K'} {G' : Geo K'} (τ : Tuner)
      (Q : Choir A G' p) :
      let setup := r.setup A τ S.chassis v.s
      setup.MimeLaw Q → ∀ i, Mimes m v.s u (setup.echo Q y i)
        (setup.echo Q (r.film tag (Garland.library X)) i) :=
    fun law _ => law hu.1.le hy (hd.reasonable _ safe) (fun j => (day _).2)

  refine ⟨⟨hy,?_⟩,?_⟩
  · intro _ _ _ τ Q _ _ _ claim _ law
    exact hd.rehearses Q _ safe (t.test hg hu hx claim) y (near τ Q law)
  · intro sour _ _ _ τ Q bnd _ law c H a top loss
    obtain ⟨_,tip⟩ := t.tip hg hu hx c (sour c)
    exact hd.repels Q bnd _ safe c _ tip H a top loss _ (near τ Q law _)

end Kitchen

public lemma Kitchen.yearly_open [Finite ι] {A : Type} [Fintype A] [HaveRep] [HaveBridge]
    (engine : Engine.API) (hk : l.Kinematics) (hh : l.HeightLaws)
    {D} (sz : l.MeterSize b D) (hg : G.Good p)
    {k : Kitchen G M A b} {L K} (clean : k.Clean p D L K) (hK : 1 ≤ K)
    (F₀) {H} (hH : IsCompact H) :
    YearlyPies (k.Open l D L K F₀ H) := by
  refine (PieSeason.yearly_climate engine hk hh sz hg k.tray hK F₀ hH).mono ?_
  intro v m climate
  obtain ⟨B',big,svc⟩ := climate.service
  refine ⟨climate.one, climate.guard, climate.room, climate.big, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ h
  exact Terms.cater ⟨climate, clean, h, big⟩ svc

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
