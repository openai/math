module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Furnace
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Caravan

/-!
# The steam dial

Mass ceiling and coin floor at the two possible insertion applications
(dust or general). Both by geometry alone. Then one fare; take tolerance
and bank size common across all sectors. The loss to shifting a price in
output comparison uses the *rank* ceiling, set before estimating the
larger packing mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open Filter Supply Vacuum Kiln
open Mirror (Gear)

/-- Parameters in an application of the dial. -/
structure Scale (M : Manometer) (d : ℕ) (T : Guides) (R ε δ : ℝ) : Prop where
  tunes : Tuned T
  dim : 0 < d
  r : 0 < R
  e : 0 < ε
  margin : 0 < δ

namespace Scale

section
variable (M : Manometer) (d : ℕ) (T : Guides) (R ε δ : ℝ)

def bound : ℝ := M.ceiling R + 1

def tip : ℝ := min (1/2) ((ε/8) / bound M R)

def ceiling : ℝ :=
  max (M.upper R δ (tip M R ε)) (M.ceiling 1 * (R+1)^d)

def floor : ℝ :=
  min (M.lower R δ (tip M R ε)) (M.gem * δ^d)

def tol : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun n : Fin (d*M.slots+1) =>
    temp n (T n) (fare ε (ceiling M d R ε δ)) * floor M d R ε δ)

def count : ℕ :=
  Finset.univ.sup (fun n : Fin (d*M.slots+1) =>
    (pilot (T n) (fare ε (ceiling M d R ε δ))).N) + 1

lemma bound_pos : 0 < bound M R := add_pos (M.ceiling_pos _) one_pos

lemma ceiling_pos : 0 < ceiling M d R ε δ :=
  (M.upper_pos ..).trans_le (le_max_left ..)

lemma count_ge {n} (hn : n ≤ d*M.slots) :
    (pilot (T n) (fare ε (ceiling M d R ε δ))).N ≤ count M d T R ε δ :=
  Nat.le_succ_of_le (Finset.le_sup (f := fun n : Fin (d*M.slots+1) =>
    (pilot (T n) (fare ε (ceiling M d R ε δ))).N) (Finset.mem_univ ⟨n,by omega⟩))

def dial : Dial where
  size := d+1
  size_pos := by omega
  bound := bound M
  bound_pos := bound_pos M
  tol := tol M d T
  count := count M d T
  tol_pos R ε δ _ e hp :=
    (Finset.lt_inf'_iff _).mpr fun _ _ =>
      mul_pos (temp_pos _ _ _ (fare_pos e (ceiling_pos ..)))
        (lt_min (M.lower_pos ..) (mul_pos M.gem_pos (pow_pos hp _)))
  degree := d
  coefBound := M.ceiling 1

end

variable {M : Manometer} {d : ℕ} {T : Guides} {R ε δ : ℝ}
  (s : Scale M d T R ε δ)
include s

lemma tip_pos : 0 < tip M R ε :=
  lt_min (by norm_num)
    (div_pos (div_pos s.e (by norm_num)) (bound_pos ..))

lemma lower {n} (hn : n ≤ d*M.slots)
    {x : ℝ} (h : floor M d R ε δ ≤ x) :
    tol M d T R ε δ ≤ temp n (T n) (fare ε (ceiling M d R ε δ)) * x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (temp_pos _ _ _ (fare_pos s.e (ceiling_pos ..))).le)
  unfold tol
  exact Finset.inf'_le _ (Finset.mem_univ (⟨n,by omega⟩ : Fin (d*M.slots+1)))

lemma shift {I : Type} (U : UFrame I) (g : I → Gear) {S : Type*} {f : S → ℝ}
    (le : ∀ i, f i ≤ tip M R ε) (deep : (∀ᶠ i in U.f, 1 ≤ (g i).c.W) ∨ f = 0) :
    ∃ η, Tick.Shift U g η ∧ (∀ i, f i ≤ η) ∧ η*bound M R ≤ ε/8 := by
  rcases deep with deep|rfl
  · exact ⟨_, ⟨s.tip_pos.le,min_le_left ..,.inl deep⟩, le,
      (le_div_iff₀ (bound_pos ..)).mp (min_le_right ..)⟩
  · exact ⟨0, ⟨le_rfl,by norm_num,.inr rfl⟩, fun _ => le_rfl, by linarith [s.e]⟩

end Scale

open Custodian
open Pillar (Orchard addC)
open scoped _root_.Topology

namespace Sector

open CategoryTheory.Langlands

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g}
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
variable {Z : Finset ℕ} {σ : Type} {P : Orchard σ} {x : Badges → σ → ℝ}
variable {W : Wallet U g P.S b} {pic : O.Still P.S}
variable (s : Sector M T d H vol rate O Z P x W pic)
local notation "ok" => Allowed H.inventory Z
local notation "n" => Fintype.card (S.Pegboard Z)
include s

lemma sound : P.Sound :=
  let ⟨_,_,h⟩ := s.trusted; h.weather.sound

lemma debit : ¬P.credit :=
  let ⟨_,_,h⟩ := s.trusted; h.weather.debit

lemma peg_le : n ≤ d*M.slots := by
  rw [s.peg, s.fits.dim]; exact Nat.mul_le_mul_left d s.fits.card

lemma budget (y f c) :
    (P.cue ok x y f).budget * Hum.vol n c = P.gross y * c^P.dim := by
  rw [s.peg, Hum.vol]
  change P.gross y * _ * _ = _
  have := Nat.factorial_pos P.dim
  field_simp

variable {A B D : Badges}

lemma gauge (a : ok A) : Gauge (W A) (P.gross (x A)) :=
  let ⟨_,_,h⟩ := s.trusted
  let ⟨t⟩ := s.broadcast
  ⟨(h.promising a).fiscal, t.scale A a⟩

lemma free_live (a : ok A) : P.Live (x A) 0 :=
  let ⟨_,_,h⟩ := s.trusted
  s.fits.free.live (h.promising a).wide

lemma add (a : ok A) (w : ok B) (c : ok D) (m : CatWords A B D) :
    x D = x A + x B :=
  let ⟨_,_,h⟩ := s.trusted
  h.add a w c m

lemma rate_eq (a : ok A) (w : ok B) (c : ok D) (m : CatWords A B D) (lag : H.Lags B A) :
    ∀ᶠ i in U.f, (rate i).unit D = (rate i).unit A :=
  let ⟨_,_,h⟩ := s.trusted
  ((s.meter a).symm.trans ((h.par a w c m lag).trans (s.meter c))).symm

lemma same (a : ok A) (w : ok B) (e : A.width = B.width) : x A = x B := by
  simpa using s.fits.linear B A 1 w a (by simpa)

lemma prize {q h} (u : Role W 1 q h)
    (a : ok u.A) (live : P.Live (x u.A) u.fee) :
    u.prize = h * P.gross (x u.A) := by
  obtain ⟨_,_,t⟩ := s.trusted
  have e : u.fee + h • 1 = addC u.fee h := funext fun _ => by simp [addC]
  have step : P.weak (x u.A) (u.fee + h • 1) := by rw [e]; exact s.sound.weak_shift live.weak h
  rw [Role.prize,(t.promising a).pay u.job.room live.weak,(t.promising a).pay u.job.room' step,
    e,s.sound.pay_shift live.mem]
  ring

lemma rank (t : Tick U g) (a : ok A) :
    Tendsto (fun i => (g i).c.rank (b.v A i) / (W A).money.unit i) U.f (𝓝 (P.gross (x A))) := by
  refine ((s.gauge a).fiscal.rank_limit t.pulse.pos ((s.gauge a).deep t.pulse)).congr fun i => ?_
  change _ = _ / (((W A).crate.stall i).width * _)
  rw [(s.gauge a).width,one_mul]

lemma bound (t : Tick U g) {R} (hr : 0 < R) (a : ok A) (up : UpTo R A) :
    ∀ᶠ i in U.f, (g i).c.rank (b.v A i) / (W A).money.unit i ≤ Scale.bound M R :=
  (s.rank t a).eventually (ge_mem_nhds ((s.fits.bound hr A a up).trans_lt
    (lt_add_of_pos_right _ one_pos)))

end Sector

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
