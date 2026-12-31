module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Theater

/-!
# Hot and cold on the night stage

All stars at equal meter can play fast. This buys both rentals. Even
the marked ice test already holds in the old epoch (with the prepared
mask).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands
open Filter Supply Vacuum Dust Kiln Custodian
open Mirror (Gear)
open Pillar (Orchard)
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {sh : ℕ → S.QuakeShape} {r : Station I l sh}
variable [Serre.Available.{0}] {v : Viewport U}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {O : BoxOffice C r v}
variable {M : Manometer} {T : Guides} {d : ℕ} {H : Shelf} {vol : Volume}
  {rate : I → RateCard}
variable {b : Books g}
variable {j : ℕ} {L : Face} {c : Cell Badge} {a : ℝ} {k : Strings.Tuning}

local notation "ι" => S.Pegboard (singleton j)
local notation "n" => Fintype.card (S.Pegboard (singleton j))
local notation "ok" => Allowed H.inventory (singleton j)

namespace Theater
variable (t : Theater M T d H vol rate O b j L c a k)
local notation "shine" => Shine H j L


abbrev Fast (_ : Theater M T d H vol rate O b j L c a k) (A : Badges) :=
  ∀ᶠ i in U.f, (rate i).unit A = (rate i).unit c.A

include t

lemma fast : t.Fast c.A := .of_forall fun _ => rfl

variable {A B D : Badges} {w z : ℝ}

lemma Fast.add (g : shine A w) (h : shine B z) (d : Disjoint A B) (lag : H.Lags B A)
    (ha : t.Fast A) : t.Fast (A ∪ B) :=
  ((t.s.rate_eq g.ok h.ok (g.add h d).ok ⟨d,rfl⟩ lag).and ha).mono
    fun _ k => k.1.trans k.2

lemma pair {A} (h : A ∈ c.G) : shine (c.A ∪ A) (a + k.width A) :=
  t.base.add (t.grain h) (t.fee.disj _ h)

lemma fast_pair {A} (h : A ∈ c.G) : t.Fast (c.A ∪ A) :=
  Fast.add t t.base (t.grain h) (t.fee.disj _ h) (t.fee.lags _ h) t.fast

lemma lag {A} (h : A ∈ c.G) (B) : H.Lags A (c.A ∪ B) := by
  intro x hx
  obtain ⟨y,u,v⟩ := t.fee.lags _ h x hx
  exact ⟨y,Finset.mem_union_left _ u,v⟩

lemma wide : ∃ w, 0 < w ∧ ∀ᶠ i in U.f, w ≤ (g i).g.W :=
  ⟨_,t.tick.pulse.pos,t.tick.pulse.room⟩

lemma thick : ∃ w, 0 < w ∧ ∀ᶠ i in U.f, w ≤ t.tick.a i :=
  ⟨_,half_pos t.tick.pulse.pos,t.tick.pulse.lim.eventually
    (le_mem_nhds (half_lt_self t.tick.pulse.pos))⟩

variable {δ : ℝ}

namespace Night
variable {t} (N : t.Night)

abbrev hall := N.stage.V.prod U
abbrev ρ := N.stage.V.prodSnd U
abbrev light := N.stage.fair.light
abbrev balcony := N.light.W.prod N.hall
abbrev π := N.light.W.prodSnd N.hall
abbrev year := N.ρ.comp N.π
abbrev player : Hum.Player (dub N.year g) := dub N.year b

lemma tango {u} (ha : shine A w) (hb : shine B z) (hd : shine D u) (eq : w+z = u)
    (cat : CatWords A B D) (lag : H.Lags B A) :
    (N.lit ha).dancer.Tango N.light.Q (Hum.sing N.player A B D)
      (N.lit hb).dancer (N.lit hd).dancer := by
  subst u
  exact (N.lit ha).tango (N.lit hb) (N.lit hd) (t.tunes n) ⟨cat,zero_add _,zero_add _⟩ rfl
    (t.dom hd.ok cat lag)

section

variable (hd : 0 < δ) {h : I → ℝ} (bound : ∃ w, 0 < w ∧ ∀ᶠ i in U.f, w ≤ h i)

def rink : Hum.Rink N.balcony ι (curve vol j L)
    (fun i => (rate (N.year i)).unit c.A) (h ∘ N.year) δ where
  s := N.light.e.s ∘ Prod.fst
  t := N.light.e.η ∘ Prod.fst
  thin := (N.stage.thin hd _ bound).mono fun i le =>
    ⟨(N.light.e.pos _).le.trans (N.light.e.le _),N.light.e.pos _,le,(rate _).unit_pos _⟩
  q := N.light.Q
  k := 1
  pos := one_pos
  ρ := t.cue.budget
  cost w hw := by rw [one_mul,t.cost w hw]; exact (t.budget _).symm

def guest (ha : shine A w) : (N.rink hd bound).Guest N.player A w where
  d := (N.lit ha).dancer
  width := (N.lit ha).radius.trans (one_mul w).symm

def patron (ha : shine A w) (fast : t.Fast A) : (N.rink hd bound).Patron N.player A w where
  toGuest := N.guest hd bound ha
  density := (N.lit ha).density
  meter := (N.lit ha).meter (fun i => (rate i).unit c.A) ((t.s.meter ha.ok).trans fast)

lemma cold (mask : Hum.Cut (dub N.ρ (b.v c.A)))
    (mark : (N.lit t.base).dancer.Marked (dub N.π mask) (a-k.debt c.G)) :
    (N.rink hd bound).Cold N.player c a k (dub N.π mask) := by
  refine ⟨N.patron hd bound t.base t.fast, ?_, ?_⟩
  · change (N.lit t.base).dancer.Marked (dub N.π mask) (1 * (a-k.debt c.G))
    rw [one_mul]
    exact mark
  · intro A ha
    exact ⟨N.guest hd bound (t.grain ha), N.patron hd bound (t.pair ha) (t.fast_pair ha),
      (N.lit (t.pair ha)).rolls,
      N.tango t.base (t.grain ha) (t.pair ha) rfl ⟨t.fee.disj _ ha,rfl⟩ (t.fee.lags _ ha)⟩

lemma hot (ha : A ∈ c.G) : (N.rink hd bound).Hot N.player c A a k := by
  refine ⟨N.patron hd bound (t.pair ha) (t.fast_pair ha), N.guest hd bound (t.grain ha), ?_⟩
  intro B hB
  obtain ⟨ne,hb⟩ := Finset.mem_erase.mp hB
  have disj := t.fee.pairs hb ha ne
  have d : Disjoint (c.A ∪ A) B := disjoint_sup_left.mpr ⟨t.fee.disj _ hb,disj.symm⟩
  have e : Disjoint (c.A ∪ B) A := disjoint_sup_left.mpr ⟨t.fee.disj _ ha,disj⟩
  have triple := (t.pair ha).add (t.grain hb) d
  exact ⟨N.guest hd bound (t.grain hb), N.patron hd bound (t.pair hb) (t.fast_pair hb),
    N.patron hd bound triple
      (Fast.add t (t.pair ha) (t.grain hb) d (t.lag hb A) (t.fast_pair ha)),
    (N.lit triple).rolls,
    N.tango (t.pair ha) (t.grain hb) triple rfl ⟨d,rfl⟩ (t.lag hb A),
    N.tango (t.pair hb) (t.grain ha) triple (add_right_comm ..)
      ⟨e,sup_right_comm ..⟩ (t.lag ha B)⟩

include hd bound in
lemma ice (api : Hum.RinkAPI) (mask : Hum.Cut (dub N.ρ (b.v c.A)))
    (mark : (N.lit t.base).dancer.Marked (dub N.π mask) (a-k.debt c.G)) :
    ∀ᶠ i in N.hall.f, Strings.Rime (g (N.ρ i)).g (b (N.ρ i)) (curve vol j L) c a k
      ((rate (N.ρ i)).unit c.A) (h (N.ρ i)) δ (mask i) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp t.many
  have e := api.ice (b := N.player) (N.year.tendsto.eventually t.on) hd
    t.fee.grain_pos t.fee.surplus (N.cold hd bound mask mark)
  exact N.π.eventually_iff.mp e

end
end Night

lemma ice (api : Hum.RinkAPI) (hd : 0 < δ) :
    ∀ᶠ i in U.f, Strings.Rime (g i).g (b i) (curve vol j L) c a k
      ((rate i).unit c.A) (g i).g.W δ ⊤ := by
  obtain ⟨N⟩ := t.night
  exact N.ρ.eventually_iff.mp (N.ice hd t.wide api ⊤ ((N.lit t.base).mask_top _))

lemma coal (api : Hum.RinkAPI) (hd : 0 < δ) (ha : A ∈ c.G) :
    ∀ᶠ i in U.f, Strings.Lava (g i).g (b i) (curve vol j L) c A a k
      ((rate i).unit c.A) δ := by
  obtain ⟨N⟩ := t.night
  have : Nonempty ι := Fintype.card_pos_iff.mp t.many
  have on := N.year.tendsto.eventually t.on
  have e := api.coal (b := N.player) (r := N.rink hd t.wide)
    on hd t.fee.grain_pos t.fee.surplus ha
    (N.hot hd t.wide ha)
  exact N.year.eventually_iff.mp e

end Theater
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
