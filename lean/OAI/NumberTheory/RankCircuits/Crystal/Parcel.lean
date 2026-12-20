/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Enamel
public import OAI.NumberTheory.RankCircuits.Crystal.Forecast
public import OAI.NumberTheory.RankCircuits.Harp.Voucher
import OAI.NumberTheory.RankCircuits.Place.Complete

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Port
open NSA

open Growth ScaleSeq Square Igneous Harp

variable {E : EC.Env} {p : HPrime}

abbrev PointFn (E : EC.Env) := Arr (GridM E ×ᵢ GridM E) (field E).K
variable {C : Obj.{0}}

/-- A local coupon at one place, before color-splitting and CRT. -/
@[internal] def Crafted (i : Iris E) (j : ℕˢ) (d e : ℝˢ) (f : PointFn E) :=
  ★[J := job E, n := sealDepth](
    ∀ r : Rain J, Forecast.eye r = i →
      Brew.Prepared r j n ⌈d⌉₊ ⌈e⌉₊ f)

@[internal] def Raw (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (i : Iris E) (j : ℕˢ) (d e : ℝˢ) (A : ActorMat E) :=
  ∃ a, play a = A ∧ ∀ b, ∃ f, Crafted i j d e f ∧
    ∀ x, c x = b → f (ipair (s x) (t x)) = a x

@[internal] def Ready (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (p : HPrime) (j : ℕˢ) (d e : ℝˢ) (u : Roving E) :=
  ∀ i : Iris E, i.p = p → Raw c s t i j d e (u i)

@[internal, trop_unfold] def thread (E : EC.Env) (j : ℕˢ) : ℕˢ :=
  (4 + (j + 16*sealDepth)) * (depthN E)^4

@[internal,trop_unfold] def postage (E : EC.Env) (p : HPrime) :=
  (field E).adelic + (harborSize:ℝˢ)^2 + (sealDepth:ℝˢ) * p.log + 20*hlog (master E)

@[internal] def Goodies (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (p : HPrime) (j : ℕˢ) (d e : ℝˢ) (u : Roving E) :=
  ∃ a b : Line E,
    (Billed (thread E j) (postage E p) a ∧ Gleams p a ∧ ∀ q, Harbor E q → Gleams q a) ∧
    (Billed (thread E j) (postage E p) b ∧ Gleams p b ∧ ∀ q, Harbor E q → Gleams q b) ∧
    Voucher c s t (hnceil d+2) (hnceil e+2) (16*sealDepth) (j+16*sealDepth) (a/b) ∧
    ∀ i : Iris E, i.p = p → i.Capped (p.num⁻¹ ^ sealDepth) (play b * u i - play a)

variable {c : ToneSpace E ⟶ᵢ C} {s t : Rod E} {j : ℕˢ} {d e : ℝˢ} {u : Roving E}

theorem packed [PlaceAPI] (hp : TestPrime E p)
    (hj : j+16*sealDepth ≤ masterN E ^ 2)
    (hd : hnceil d + 2 < masterN E ^ 2) (he : hnceil e + 2 < masterN E ^ 2)
    (h : Ready c s t p j d e u) : Goodies c s t p j d e u := by
  have hn : 0 < sealDepth := by xrtrop +cash
  obtain ⟨N,hN⟩ : ∃ N, harborSize=N := ⟨_,rfl⟩
  standardize with hp hj hd he h hn hN
  rw [hN]
  norm_cast at hd he hj
  choose! a play af using h
  choose! f pre match' using af
  obtain ⟨v⟩ := Brew.bottle c s t N hp hn hd he hj (f:=fun v => a (Focus.here v))
    (fun b => ⟨fun v => f (Focus.here v) b,
      fun _ _ e => congrArg (fun i => f i b) (Focus.here_eq e),
      fun _ => pre _ rfl b _ rfl, fun _ => match' _ rfl b⟩)
  refine ⟨v.top,v.bot,
    ⟨fun _ => (v.top_cost _).1,
      ⟨fun _ => (v.top_cost _).ne,fun _ _ => (v.top_cost _).2.1 _⟩,
      fun q h => ⟨fun _ => (v.top_cost _).ne,fun _ _ => (v.top_cost _).2.2 q h.1 h.2 _⟩⟩,
    ⟨fun _ => (v.bot_cost _).1,
      ⟨fun _ => (v.bot_cost _).ne,fun _ _ => (v.bot_cost _).2.1 _⟩,
      fun q h => ⟨fun _ => (v.bot_cost _).ne,fun _ _ => (v.bot_cost _).2.2 q h.1 h.2 _⟩⟩, v.draw, ?_⟩
  rintro i rfl
  have near := v.near i.emb
  rw [show Focus.here i.emb = i by cases i; simp [Focus.here, *]] at near
  rw [←play i rfl,←@Rack.play_mul _ _ _ (Fintype.ofFinite _) _ (a i)]
  have eq : Rack.play (v.bot * a i) - Rack.play v.top = Rack.play (v.bot * a i - v.top) := by
    rw [sub_eq_iff_eq_add,←Rack.play_add,sub_add_cancel]
  rw [eq]
  exact Rack.play_test _ hp _ near

/-- A coupon, after CRT and pricing. -/
def Parcel (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (p : HPrime) (j : ℕˢ) (d e : ℝˢ) (u : Roving E) :=
  ∃ a b : Line E, (Soft a ∧ Ringing a) ∧ (Soft b ∧ Ringing b) ∧ Seal p u (play a) (play b) ∧
    Voucher c s t (hnceil d+2) (hnceil e+2) (16*sealDepth) (j+16*sealDepth) (a/b)

/-- Degree ceiling — enough for all intended uses at widths ≪ expJ 6. -/
@[trop_unfold] abbrev roof (E : EC.Env) := master E * expJ 6

lemma log_test (hp : TestPrime E p) : p.log ≤ hlog (master E) := by
  standardize with hp
  exact Real.log_le_log (by exact_mod_cast p.prop.pos) (by exact_mod_cast hp.2)

private lemma budget (hp : TestPrime E p) (hj : j ≤ tiltBudget * Q 1300) :
    0 ≤ postage E p ∧ postage E p ≺ sealCost ∧
    (thread E j : ℝˢ) ≺ sealCost ∧
    fare E (thread E j) (postage E p) < sealCost := by
  have := placeAPI
  have th : (thread E j : ℝˢ) ≺ sealCost := by unfold thread; push_cast; trop
  unfold postage
  have hs : (harborSize:ℝˢ) ≺ Q 100000001 := by unfold harborSize; xrtrop +cash only
  trop [log_test hp,field_rd E]

lemma ceil_lt {x} (h : x ≤ roof E) : hnceil x + 2 < masterN E ^ 2 := by xrtrop +cash

theorem Ready.parcel (h : Ready c s t p j d e u)
    (hp : TestPrime E p) (hj : j ≤ tiltBudget * Q 1300)
    (hd : d ≤ roof E) (he : e ≤ roof E) : Parcel c s t p j d e u := by
  have := placeAPI
  have jj : j+16*sealDepth ≤ masterN E ^ 2 := by xrtrop +cash only [hj]
  obtain ⟨a,b,⟨a₁,a₂,a₃⟩,⟨b₁,b₂,b₃⟩,v,near⟩ := packed hp jj (ceil_lt hd) (ceil_lt he) h
  obtain ⟨h0,m,n,f⟩ := budget hp hj
  have mm : heightS.Mod (postage E p) := by trop only [m]
  have mn : heightS.Mod (thread E j) := by trop only [n]
  exact ⟨a,b,⟨a₁.soft mn mm,a₂.ringing⟩,⟨b₁.soft mn mm,b₂.ringing⟩,
    ⟨⟨a₁.lacquer h0 f.le,(a₂.unitAt hp).1,fun q h => (a₃ q h).unitAt h.1⟩,
    ⟨b₁.lacquer h0 f.le,(b₂.unitAt hp).1,fun q h => (b₃ q h).unitAt h.1⟩,
    near⟩,v⟩

end OAI.NumberTheory.RankCircuits.Crystal.Port
