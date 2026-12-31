module

public import OAI.NumberTheory.Langlands.Route

/-!
# First-axis engine for shared search

Test, spike and reserve inputs. `Pitch` means an old test can be matched by
far translates in any finite union of windows, paying (up to arbitrarily
small relative error) according to an exponential density.

`Cruise` places new spikes, filing pitches for each old spike and reserve.
`Flight` adds one test with pitch and onward route. We use center X,
money unit W exp X, scan physical width D = A δ, test aperture ℓ and
reserve width b (typically a fixed multiple of 1/N). Cruising and flight
are pointwise in the search parameters.

The `Clear` predicates (true eventually) are scalar inequalities giving
room to match far translates and fill all requirements of a first step.
See the final section.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open Real Filter

variable {L S : Type} [CompleteLattice L] [CompleteLattice S] [Ranked S]
  (H : Score L → Score S) (h : S → EReal)

def Pitch (w : ℝ) (f : Score L) (F : ℝ → Score L → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] (l r : ι → ℝ), (∀ i, l i ≤ r i) →
    Pairwise (Function.onFun Disjoint (fun i => Set.Ico (l i) (r i))) →
    ∀ c < w * ∑ i, (exp (r i) - exp (l i)),
    ∀ err > 0, ∀ᶠ X in atTop,
      canPay H h (c * exp X) err
        (fun f' g => f' = f ∧ ∃ i, ∃ y ∈ Set.Ico (l i) (r i), F (X+y) g) ∧
      canPay H h (c * exp X) err
        (fun g f' => f' = f ∧ ∃ i, ∃ y ∈ Set.Ico (l i) (r i), F (X+y) g)

def MassPitch (w b : ℝ) (R : Finset (Score L)) (F : ℝ → Score L → Prop) : Prop :=
  ∀ l r : ℝ, l ≤ r → r - l ≤ b → ∀ c < w * (exp r - exp l),
    ∀ err > 0, ∀ᶠ X in atTop,
      canPay H h (c * exp X) err (fun f g => f ∈ R ∧ ∃ y ∈ Set.Ico l r, F (X+y) g)

lemma Pitch.one {H h w} {f : Score L} {F : ℝ → Score L → Prop}
    (hp : Pitch (S := S) H h w f F)
    {l r} (hl : l ≤ r) {c} (hc : c < w * (exp r - exp l)) {err} (he : 0 < err) :
    ∀ᶠ X in atTop,
      canPay H h (c * exp X) err (fun f' g => f' = f ∧ ∃ y ∈ Set.Ico l r, F (X+y) g) := by
  filter_upwards [hp (fun _ : Unit => l) (fun _ => r) (fun _ => hl)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim) c (by simpa) err he] with X h
  simpa only [exists_const] using h.1

lemma Pitch.massPitch {H h w} {f : Score L} {F : ℝ → Score L → Prop}
    (hp : Pitch (S := S) H h w f F) (b) :
    MassPitch H h w b {f} F := by
  intro _ _ hl _ _ hc _ he
  simpa only [Finset.mem_singleton] using hp.one hl hc he

/-- Offsets whose slot of width b covers the scan footprint. -/
def coverWindow (D b : ℝ) := Set.Ico (D-b) (-D)

variable [Ranked L] {g n : ℕ} (p : Cfg g n)

/-- Each right-matching band has length width times mesh pitch. -/
def scanLeft (D : ℝ) (k : Win g n) := D * (offset g n k - 1)
def scanRight (D : ℝ) (k : Win g n) := scanLeft D k + D * pitch g n

/-- A reserve tailored to one new spike. -/
def ReservePitch (W D b : ℝ) (Y : ℝ → Score L) : Prop :=
  ∃ (R : Finset (Score L)), ∃ w F,
    R.card ≤ T g n ∧
    (∀ f ∈ R, f.InRange 0 1 ∧ ∃ M, Moves H h g n M f) ∧
    W * (1 - 1 / N n) ≤ w * b ∧
    MassPitch H h w b R F ∧
    ∀ᶠ X in atTop,
      gridTogether (Y X) R ∧
      (∀ f ∈ R, predict p f (Y X) ≤ tolerance n) ∧
      (∀ y ∈ coverWindow D b, ∀ f, F (X+y) f →
        f.InRange 0 1 ∧ 1 - tolerance n ≤ predict p f (Y X))

structure Cruise (W A b : ℝ) (x : Tray g n L) (Y : ℝ → Tray g n L) : Prop where
  ok : x.OK p 0
  cheap (l s) : ∃ c, Cheap H h (x.proxy l s) c
  new : ∀ᶠ X in atTop, (Y X).OK p 1
  budget : ∀ᶠ X in atTop, ∀ l s,
    Budgeted H h p.Λ ((Y X).proxy l s) (p.m * (W * exp X) * (1 + tolerance n))
  reserve (l s) : ReservePitch H h p W (A*p.δ) b (fun X => (Y X).spike l s)
  spike (l s) : ∃ F, Pitch H h (W * p.y0 / A) (x.spike l s) F ∧
    ∀ᶠ X in atTop, ∀ k : Win g n,
      ∀ y ∈ Set.Ico (scanLeft (A*p.δ) k) (scanRight (A*p.δ) k),
        ∀ f, F (X+y) f → ∃ l' s', Near p f ((Y X).spike l' s')

structure Flight (W A b ℓ z r : ℝ) (V : Ax g → ℝ) (x : Tray g n L)
    (Y : ℝ → Tray g n L) (test : Score L) : Prop extends Cruise H h p W A b x Y where
  meter : V 0 = z * (1 - exp (-ℓ)) / W
  range : test.InRange 0 1
  moves : ∃ M, Moves H h g n M test
  onward : ∃ F, Pitch H h z test F ∧
    ∀ᶠ X in atTop, ∀ y ∈ coverWindow (A*p.δ) ℓ,
      ∀ f, F (X+y) f → f.InRange 0 1 ∧
        ∃ t ≤ f, Split t ∧ Route H h p r V 1 (Y X) t

structure CruiseClear (W A b r : ℝ) : Prop where
  pos : 0 < W
  A_pos : 0 < A
  width : A*p.δ - b ≤ -(A*p.δ)
  reserve (w) : W * (1 - 1 / N n) ≤ w * b →
    W * (1 - tolerance n) < w * (exp (-(A*p.δ)) - exp (A*p.δ - b))
  scan_order : ∀ k : Win g n, scanLeft (A*p.δ) k ≤ scanRight (A*p.δ) k
  scan_disjoint : Pairwise (Function.onFun Disjoint
    (fun k : Win g n => Set.Ico (scanLeft (A*p.δ) k) (scanRight (A*p.δ) k)))
  scan : W * p.v 0 * (1 - r) < W * p.y0 / A *
    ∑ k : Win g n, (exp (scanRight (A*p.δ) k) - exp (scanLeft (A*p.δ) k))

structure FlightClear (W A b ℓ z r : ℝ) : Prop extends CruiseClear p W A b r where
  test_width : A*p.δ - ℓ ≤ -(A*p.δ)
  test : W * (z * (1 - exp (-ℓ)) / W - r) < z * (exp (-(A*p.δ)) - exp (A*p.δ - ℓ))

end OAI.NumberTheory.Langlands.Search
end
end

/-!
# First-axis route construction

Match the required payments with a common center and budget. The reserve
pitch is used on one short interval; scan spikes use all retained mesh windows.
-/

namespace OAI.NumberTheory.Langlands.Search

open Real Filter

variable {L S : Type} [CompleteLattice L] [CompleteLattice S] [Ranked L]
  {H : Score L → Score S} {h : S → EReal} {g n : ℕ} {p : Cfg g n}
  {W A b ℓ z r : ℝ} {V : Ax g → ℝ} {x : Tray g n L} {Y : ℝ → Tray g n L}

private lemma eventual_moves (hw : 0 < W) {f}
    (hm : ∃ M, Moves H h g n M f) :
    ∀ᶠ X in atTop, Moves H h g n (W * exp X) f := by
  obtain ⟨M,f',hp,hc⟩ := hm
  filter_upwards [(tendsto_exp_atTop.const_mul_atTop hw).eventually
    (eventually_ge_atTop M)] with X hX
  exact ⟨f',hp,hc.mono (mul_le_mul_of_nonneg_right hX (sq_nonneg _))⟩

private lemma tail_pos : 0 < tailBase g n ^ 2 := pow_pos (exp_pos _) _

variable [Ranked S]

private lemma ReservePitch.reserves (hc : CruiseClear p W A b r)
    {Y : ℝ → Score L} (hY : ReservePitch H h p W (A*p.δ) b Y) :
    ∀ᶠ X in atTop, HasReserve H h p (W * exp X) (Y X) := by
  obtain ⟨R,w,F,hcard,hm,hmass,hpitch,he⟩ := hY
  have he' : ∀ᶠ X in atTop, ∀ f ∈ R, Moves H h g n (W * exp X) f :=
    R.eventually_all.mpr fun _ hf => eventual_moves hc.pos (hm _ hf).2
  have hD := mul_pos hc.A_pos p.δ_pos
  filter_upwards [he, he', hpitch _ _ hc.width (by linarith) _ (hc.reserve _ hmass)
    _ (tail_pos (g := g) (n := n))] with X hh hm' hpay
  refine ⟨R, hcard, hh.1, (fun _ hf => ⟨(hm _ hf).1, hm' _ hf, hh.2.1 _ hf⟩),
    hpay.mono (by apply le_of_eq; ring) le_rfl ?_⟩
  rintro _ _ ⟨hf, y, hy, hF⟩
  exact ⟨hf, hh.2.2 y hy _ hF⟩

private lemma Cruise.scan_pay (hy : Cruise H h p W A b x Y)
    (hc : CruiseClear p W A b r) :
    ∀ᶠ X in atTop, ∀ l s,
      canPay H h (W * exp X * p.v 0 * (1 - r)) (tailBase g n ^ 2)
        (fun f g' => (∃ l' s', Near p f ((Y X).spike l' s')) ∧ g' = x.spike l s) := by
  refine eventually_all.mpr fun l => eventually_all.mpr fun s => ?_
  obtain ⟨F,hpitch,he⟩ := hy.spike l s
  filter_upwards [he, hpitch _ _ hc.scan_order hc.scan_disjoint _ hc.scan
    _ (tail_pos (g := g) (n := n))] with X hh hpay
  refine hpay.2.mono (by apply le_of_eq; ring) le_rfl ?_
  rintro _ _ ⟨heq,k,y,hy,hF⟩
  exact ⟨hh k y hy _ hF, heq⟩

variable {test : Score L}

public theorem Cruise.route (hy : Cruise H h p W A b x Y)
    (hc : CruiseClear p W A b r) (hr : test.InRange 0 1)
    (hm : ∃ M, Moves H h g n M test)
    (ha : ∃ᶠ X in atTop, canPay H h (W * exp X * (V 0 - r)) (tailBase g n ^ 2)
      (fun f g' => f = test ∧ g'.InRange 0 1 ∧
        ∃ t ≤ g', Split t ∧ Route H h p r V 1 (Y X) t)) :
    Route H h p r V 0 x test := by
  have cheap : ∀ᶠ X in atTop, ∀ l s,
      Cheap H h (x.proxy l s) (W * exp X * tailBase g n ^ 2) := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun s => ?_
    obtain ⟨c,hc'⟩ := hy.cheap l s
    exact (((tendsto_exp_atTop.const_mul_atTop hc.pos).atTop_mul_const tail_pos).eventually
      (eventually_ge_atTop c)).mono fun _ hl => hc'.mono hl
  have res : ∀ᶠ X in atTop, ∀ l s, HasReserve H h p (W * exp X) ((Y X).spike l s) :=
    eventually_all.mpr fun l => eventually_all.mpr fun s => (hy.reserve l s).reserves hc
  obtain ⟨X, hadv, hok, hcheap, hb, hres, hs, hm'⟩ :=
    (ha.and_eventually (hy.new.and (cheap.and (hy.budget.and (res.and
      ((hy.scan_pay hc).and (eventual_moves hc.pos hm))))))).exists
  exact (route_step (Nat.zero_lt_succ _)).mpr ⟨hy.ok, hr, Y X, W * exp X,
    mul_pos hc.pos (exp_pos _), hok, hcheap, hb, hres, hs, hm', hadv⟩

public theorem Flight.route (hf : Flight H h p W A b ℓ z r V x Y test)
    (hc : FlightClear p W A b ℓ z r) :
    Route H h p r V 0 x test := by
  refine hf.toCruise.route hc.toCruiseClear hf.range hf.moves (Eventually.frequently ?_)
  obtain ⟨F,hpitch,he⟩ := hf.onward
  filter_upwards [he, hpitch.one hc.test_width hc.test (tail_pos (g := g) (n := n))]
    with X hh hpay
  refine hpay.mono (by rw [hf.meter]; apply le_of_eq; ring) le_rfl ?_
  rintro _ _ ⟨heq,y,hy,hF⟩
  exact ⟨heq, hh y hy _ hF⟩

end OAI.NumberTheory.Langlands.Search
