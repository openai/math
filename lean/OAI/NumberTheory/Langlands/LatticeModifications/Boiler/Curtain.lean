module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Ballet
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Lights

/-!
# Closing night

Buying frost: prepare one mask on the stage, use it twice --- in
the trip price test and after magnification in the dance.

Ignition follows by combining the tests.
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


include t

variable {R ε μ δ : ℝ} {X : Badges}
local notation "mass" => Scale.ceiling M d R ε μ
local notation "toll" => Scale.tol M d T R ε μ
local notation "m" => a - k.debt c.G
local notation "D" => X ∪ c.A

lemma frost (gift : Hum.GiftAPI) (api : Hum.RinkAPI)
    (s : Scale M d T R ε μ) (hx : H.Unary j X) (ex : H.Appends L c X)
    (ar : a ≤ R) (up : UpTo R X) (margin : μ ≤ m) (hd : 0 < δ) :
    ∀ᶠ i in U.f, Slabs (g i).g fun h =>
      Strings.Glaze (g i).g (b i) (curve vol j L) c X a k ((rate i).unit c.A) h δ
        ((rate i).unit X) ε toll := by
  have cat : CatWords X c.A D := ⟨ex.disj,rfl⟩
  have x := Allowed.unary hx
  have y := t.base.ok
  have z := Allowed.unary (unary hx t.fee.base)
  have rp := add_pos s.r one_pos
  have me : m ≤ a := sub_le_self _ (Strings.Tuning.Warm.debt_nn t.fee.grain_pos)
  have weak := (t.radius X hx).2 R s.r fun i => by
    by_cases h : i ∈ L
    · rw [ray,ite_eq_left h]; exact up i
    · rw [ray,ite_eq_right h,width_zero (fun p => h (ex.face p))]
  let u : t.Part := (t.s.gauge x).plain t.tick
    ⟨x,.zero,le_rfl,rp,by rw [smul_zero,sub_zero]; exact weak⟩
  let w : t.Part := (t.s.gauge z).plain t.tick
    ⟨z,.zero,le_rfl,add_pos rp t.base.pos,by
      rw [smul_zero,sub_zero,t.s.add x y z cat,t.shape t.base,add_smul,add_sub_add_right_eq_sub]
      exact weak⟩
  have trip : Trip r {j} (T n) t.tick (fun _ : Unit => u) (fun _ => t.star t.base) w
      (R+1) m mass ε toll 0 (t.P.gross (t.x D)+1) := {
    positive := s.e
    price := Scale.ceiling_pos ..
    pos := s.margin.trans_le margin
    le := (me.trans ar).trans (le_add_of_nonneg_right zero_le_one)
    dim := t.many
    tunes := t.tunes _
    shift := ⟨le_rfl,by norm_num,.inr rfl⟩
    cost := by rw [zero_mul]; exact div_nonneg s.e.le (by norm_num)
    left _ := le_rfl
    right _ := me
    upper := (t.budget _).trans_le
      ((mul_le_mul_of_nonneg_right t.range.2 (pow_nonneg rp.le _)).trans (le_max_right ..))
    lower := s.lower t.s.peg_le ((min_le_right _ (M.gem*μ^d)).trans
      ((mul_le_mul t.range.1 (pow_le_pow_left₀ s.margin.le margin d)
        (pow_nonneg s.margin.le _) (M.gem_pos.le.trans t.range.1)).trans_eq (t.budget _).symm))
    full _ := t.full t.base
    mix _ := ⟨cat,zero_add _,zero_add _⟩
    route := .inl ⟨by simp,fun _ => t.dom z cat ex.lags⟩
    exact _ := ⟨rfl,rfl⟩
    final := by simp only [add_zero]; exact le_rfl
    bound := (t.s.rank t.tick z).eventually (ge_mem_nhds (lt_add_of_pos_right _ one_pos))
  }
  obtain ⟨N,hires⟩ := t.book (fun e : Bool => cond e u w)
  obtain ⟨Q,base,wear,mark⟩ := (N.lit t.base).mask me
  have ice := N.ice hd t.thick api Q mark
  have packed := trip.masks N.stage gift (fun _ => hires true) (fun _ => N.hires t.base)
    (hires false) (Q := fun _ => Q) (fun _ => wear) (fun _ => le_top)
  apply N.ρ.eventually_iff.mp
  have rx := N.ρ.tendsto.eventually (t.s.meter x)
  have ry := N.ρ.tendsto.eventually (t.s.meter y)
  have rz := N.ρ.tendsto.eventually ((t.s.meter z).trans (t.s.rate_eq x y z cat ex.lags))
  filter_upwards [ice,packed,rx,ry,rz,N.ρ.tendsto.eventually t.tick.pulse.years]
    with i cold hp mx my mz years
  obtain ⟨l,bh⟩ := t.tick.ticks (N.ρ i)
  refine ⟨l,_,years.1,bh,Q i,base i,cold,?_⟩
  intro E e p _ cost
  change Passage b (fun _ : Unit => X) (fun _ => c.A) D (N.ρ i) (fun _ => Q i) _ _ _ _ at hp
  unfold Passage at hp
  dsimp only at hp
  rw [mx,my,mz] at hp
  exact Parcel.pack_one hp ((rate _).unit_pos X) E e p cost

end Theater

variable [EpisodeKit] [Pillar.Kit.{1}] [SemiRotorKit.{0,0}]

lemma Furnace.steam {m} (f : Furnace (g := g) M T d H vol rate O m)
    (tunes : Tuned T) (dim : 0 < d) (gift : Hum.GiftAPI) (rink : Hum.RinkAPI) :
    Steam U H (Scale.dial M d T) rate g m vol where
  speed := f.speed
  rank := f.rank
  bound := f.bound
  curve_law fee := let ⟨t⟩ := f.theater tunes dim (Strings.Fee.flat_of fee); t.curve_law
  emit := f.emit
  cube := f.cube (Nat.lt_succ_self d)
  ice fee _ hd :=
    let ⟨t⟩ := f.theater tunes dim (Strings.Fee.flat_of fee)
    (t.ice rink hd).mono fun _ h => h.ice
  coal fee _ ha _ hd :=
    let ⟨t⟩ := f.theater tunes dim (Strings.Fee.flat_of fee)
    (t.coal rink hd ha).mono fun _ h => h.coal
  frost hr he hb fee hx ex ar up margin _ hd := by
    obtain ⟨t⟩ := f.theater tunes dim (Strings.Fee.flat_of fee)
    have e := t.frost gift rink ⟨tunes,dim,hr,he,hb⟩ hx ex ar up
      (by rw [Strings.flat_debt]; exact margin) hd
    exact e.mono fun _ ⟨k,h,p,q,u⟩ => ⟨k,h,p,q,u.frost⟩
  trim hr he hb := f.trim ⟨tunes,dim,hr,he,hb⟩ gift
  bank hr he hb _ many _ _ _ h up _ := f.bank ⟨tunes,dim,hr,he,hb⟩ gift many h up

omit [Serre.Available] in
lemma flame_active (tunes : Tuned T) (dim : 0 < d) (gift : Hum.GiftAPI) (rink : Hum.RinkAPI) :
    Ignites M T d (Scale.dial M d T) := by
  refine ⟨rfl, ?_⟩
  intros
  rename_i le f
  exact ⟨(f.mono le).steam tunes dim gift rink, f.ashes⟩

omit [Serre.Available] in
theorem furnace_from_api (gift : Hum.GiftAPI) (rink : Hum.RinkAPI) :
    FurnaceKit where
  ignite _ _ _ tunes dim := ⟨_, flame_active tunes dim gift rink⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
