module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Pilot.PinLimit
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove

/-!
# Passing wiring to the ultralimit

On a pair of successive tiny cells, the links furnish the desired
strict-containment arrow system at the limit. Using three cells gives
two systems with interleaving. This is all the asymptotic evidence needed.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

variable {R : Arith} {P : PrimePlaces R} {t : Terrain} {L : ℝ}

namespace Pilot

variable (r : Pilot t P L) {A A' B B' : ETape P L}

variable (D E : Tiny t L r.u)

private abbrev link (A B : ETape P L) (X Y : t.Frame L) (n) :=
  (r.w n).link A B (D.cell n) (E.cell n) X Y

private def span : Family t r.m r.N :=
  fun {A B} hA hB X Y =>
    (r.pinRep D hA hB X).mor (r.pinRep E hB hA Y) (r.link D E A B X Y)

variable (hA : A.Valid) (hB : B.Valid) {X Y X' Y' : t.Frame L}

private lemma pick2 {F : Filter ℕ} {S T : ℕ → Type}
    [∀ n, Nonempty (S n)] [∀ n, Nonempty (T n)]
    {p : ∀ n, S n → T n → Prop} (h : ∀ᶠ n in F, ∃ x y, p n x y) :
    ∃ (x : ∀ n, S n) (y : ∀ n, T n), ∀ᶠ n in F, p n (x n) (y n) := by
  choose! x y hxy using fun n (hn : ∃ x y, p n x y) => hn
  exact ⟨x,y,h.mono hxy⟩

private lemma square (hA' : A'.Valid) (hB' : B'.Valid)
    (f : ∀ n, Mor (r.series A B X 0 n).obj (r.series A' B' X' 0 n).obj)
    (g : ∀ n, Mor (r.series B A Y 0 n).obj (r.series B' A' Y' 0 n).obj)
    (h : ∀ᶠ n in r.U.f, (r.link D E A B X Y n).Square
      (r.link D E A' B' X' Y' n) (f n) (g n)) :
    r.span D E hA hB X Y ≫ₐ (r.slot B hA Y 0).mor (r.slot B' hA' Y' 0) g =
      (r.slot A hB X 0).mor (r.slot A' hB' X' 0) f ≫ₐ r.span D E hA' hB' X' Y' := by
  unfold Link.Square at h
  obtain ⟨i,j,hij⟩ := pick2 h
  have hi := r.pinRep_lift D hA hB X hA' hB' X' (l := i) (f := f)
    (hij.mono fun _ hh => hh.1)
  have hj := r.pinRep_lift E hB hA Y hB' hA' Y' (l := j) (f := g)
    (hij.mono fun _ hh => hh.2.1)
  unfold span
  rw [← hi, ← hj, ← Rep.mor_seq, ← Rep.mor_seq]
  exact Rep.mor_congr _ _ (hij.mono fun _ hh => hh.2.2)

section
variable [GoodModelAPI] (q : Nat.Primes) (a b : ℝ)
local notation "F" => P.reduce q a b

private lemma winSquare
    (f : ∀ n, Mor (F (r.series A B X 0 n).obj) (F (r.series A B X' 0 n).obj))
    (g : ∀ n, Mor (F (r.series B A Y 0 n).obj) (F (r.series B A Y' 0 n).obj))
    (h : ∀ᶠ n in r.U.f, (r.link D E A B X Y n).WindowSquare
      (r.link D E A B X' Y' n) (P.place q) a b (f n) (g n)) :
    (F).map (r.span D E hA hB X Y) ≫ₐ
        (r.slot B hA Y 0).winMor (r.slot B hA Y' 0) (r.br q) g =
      (r.slot A hB X 0).winMor (r.slot A hB X' 0) (r.br q) f ≫ₐ
        (F).map (r.span D E hA hB X' Y') := by
  simp only [Link.WindowSquare] at h
  obtain ⟨i,j,hij⟩ := pick2 h
  have hi := r.pinRep_winLift D hA hB X q a b hA hB X' (l := i) (f := f)
    (hij.mono fun _ hh => hh.1)
  have hj := r.pinRep_winLift E hB hA Y q a b hB hA Y' (l := j) (f := g)
    (hij.mono fun _ hh => hh.2.1)
  unfold span
  rw [← hi, ← hj, ← Rep.winMor_reduce _ _ (r.br q), ← Rep.winMor_reduce _ _ (r.br q),
    ← Rep.winMor_seq, ← Rep.winMor_seq]
  exact Rep.winMor_congr _ _ _ (hij.mono fun _ hh => hh.2.2)

private lemma far (X Y : t.Frame L) (y : Sb (F (B.S Y 0).obj)) :
    (r.pinRep D hA hB X).win (r.br q)
      (fun n => (r.link D E A B X Y n).far (P.place q) a b y) =
      (r.span D E hA hB).view X Y q a b y := by
  have h := (r.pinRep D hA hB X).win_pull (r.pinRep E hB hA Y) (r.br q)
    (fun n => (F).map (r.link D E A B X Y n))
    (fun n => (r.pin E B A Y n).view (P.place q) a b y)
  rw [pinRep_view, Rep.winMor_reduce] at h
  exact h

end

private lemma other (X Y : t.Frame L) (y : (B.S Y 0).Cut) :
    (r.pinRep D hA hB X).Cut (fun n => (r.link D E A B X Y n).other y)
      ((r.span D E hA hB).read X Y y) :=
  (r.pinRep_read E hB hA Y y).pull _ (r.link D E A B X Y)

variable (hDE : ∀ n, Next (D.cell n) (E.cell n))

include hA hB hDE in
private lemma eventually_good (h : Inside X Y) :
    ∀ᶠ n in r.U.f, (r.w n).Compatible A B (D.cell n) (E.cell n) X Y ∧
      (r.w n).Cuts (r.r n) A B (D.cell n) (E.cell n) X Y :=
  ((D.eventually_buffer h).filter_mono r.free).mono fun n hn =>
    (r.good n).link hA hB (D.broad n) (E.broad n) (hDE n) hn

private lemma balance {j u v x y : ℝ} {vs xs ys : ℕ → ℝ}
    (hv : Tendsto (fun n => (r.H n).rank * vs n) r.U.f (𝓝 v))
    (hx : Tendsto (fun n => (r.H n).rank * xs n) r.U.f (𝓝 x))
    (hy : Tendsto (fun n => (r.H n).rank * ys n) r.U.f (𝓝 y))
    (h : ∀ᶠ n in r.U.f, Balance j u (vs n) (xs n) (ys n)) :
    Balance j u v x y := by
  have h₁ := (hv.sub hx).sub (hv.const_mul j)
  have h₂ := (hv.sub hy).sub (hv.const_mul u)
  have hr (n) : 0 ≤ (r.H n).rank := by
    rw [r.rank]
    exact inv_nonneg_of_nonneg (r.pos n).le
  refine ⟨ge_of_tendsto h₁ ?_, le_of_tendsto_of_tendsto h₁ h₂ ?_⟩
  · filter_upwards [h] with n hn
    convert mul_nonneg (hr n) hn.1 using 1
    ring
  · filter_upwards [h] with n hn
    convert mul_le_mul_of_nonneg_left hn.2 (hr n) using 1 <;> ring

include hDE in
private lemma span_good [GoodModelAPI] : (r.span D E hA hB).Good where
  res h h' hx hy := by
    rw [← r.slot_res hA, ← r.slot_res hB]
    apply r.square
    filter_upwards [r.eventually_good D E hA hB hDE h,
      (D.eventually_buffer h').filter_mono r.free] with n hn hn'
    exact hn.1.res hn' hx hy
  cross h h' hx hy := by
    rw [← r.slot_cross hA, ← r.slot_cross hB]
    apply r.winSquare
    filter_upwards [r.eventually_good D E hA hB hDE h,
      (D.eventually_buffer h').filter_mono r.free] with n hn hn'
    exact hn.1.cross hn' hx hy
  fixed {y} hy {X Y} h := by
    refine r.slot_fixed hB
      (r.pinRep_push D hA hB X (r.other D E hA hB X Y _)) ?_
    filter_upwards [r.eventually_good D E hA hB hDE h] with n hn
    exact hn.2.fixed hy
  backed {y} hy {ρ c} hc := by
    obtain ⟨z,hz,hcz,hrz⟩ := r.coeff_backing hB hc
    refine ⟨z,hcz,hrz, fun {X Y} h => ?_⟩
    refine (r.pinRep_push D hA hB X (r.other D E hA hB X Y (y Y 0))).mono
      ((r.rep hB).Cut_tensor_left (r.diag.bridge _) hz) ?_
    filter_upwards [r.eventually_good D E hA hB hDE h] with n hn
    exact hn.2.backed hy hc
  product {x y _ _} hx hy {X Y} h := by
    have j := r.pinRep_read D hA hB X (x X 0)
    have k := r.other D E hA hB X Y (y Y 0)
    refine r.balance (r.tendsto_source_rank D hA hB X) (j.sup k).tendsto_rk k.tendsto_rk ?_
    filter_upwards [r.eventually_good D E hA hB hDE h] with n hn
    exact hn.2.product hx hy
  window {q x y _ _} hx hy hy' {X Y} h {a b} hle := by
    dsimp only
    rw [← r.pinRep_view D hA hB, ← r.far, ← Rep.win_sup]
    have ht := (r.tendsto_source_rank D hA hB X).const_mul (b-a)
    simp_rw [mul_left_comm (b-a) ((r.H _).rank)] at ht
    refine r.balance ht (Rep.tendsto_len ..) (Rep.tendsto_len ..) ?_
    filter_upwards [r.eventually_good D E hA hB hDE h, (r.escape q).filter_mono r.free]
      with n hn hne
    exact hn.2.window hne hx hy hy' hle

include hDE in
private lemma family_good [GoodModelAPI] : Family.Good (r.span D E) where
  good hA hB := r.span_good D E hA hB hDE
  natural {A A'} hA hA' f := by
    refine ⟨(r.rep hA).mor (r.rep hA') (fun n => f.tape (r.u n)), fun {B} hB {X Y} h => ?_⟩
    rw [← r.slot_mor_left, ← r.slot_mor hB]
    apply r.square
    filter_upwards [r.eventually_good D E hA hB hDE h] with n hn
    exact hn.1.natural hA' f

include hDE in
private lemma interleave (F : Tiny t L r.u) (hEF : ∀ n, Next (E.cell n) (F.cell n)) :
    (r.span D E hA hB).Interleave (r.span E F hB hA) := by
  intro X Y Z h h'
  rw [← r.slot_res hB, span, span]
  rw [← Mor.seq_aid ((r.pinRep E hB hA Y).mor ..),
    ← r.pinRep_mor F hA hB Z,
    ← Mor.aid_seq ((r.slot A hB X 0).mor ..),
    ← r.pinRep_mor D hA hB X,
    ← Rep.mor_seq, ← Rep.mor_seq, ← Rep.mor_seq]
  apply Rep.mor_congr
  filter_upwards [r.eventually_good D E hA hB hDE h, (E.eventually_buffer h').filter_mono r.free]
    with n hn hn'
  exact hn.1.interleave (F.broad n) (hEF n) hn' (h.le.trans h'.le)

include r in
theorem evidence [GoodModelAPI] : Evidence t P L := by
  obtain ⟨D,E,F,hDE,hEF⟩ := r.triple
  exact ⟨r.m, r.N, r.span D E, r.span E F, r.diag.strong, r.hv,
    fun h => ⟨r.neutral_N h, r.rank_N h⟩,
    r.family_good D E hDE, r.family_good E F hEF,
    fun hA hB => r.interleave D E hA hB hDE F hEF⟩

end Pilot

/-- In a valid base, run wiring to obtain all the evidence. -/
theorem Wiring.evidence [Base.HaveHome] [DiagonalAPI] [GoodModelAPI]
    {B : Base} [B.Valid] (hL : 2 * t.L ≤ L)
    (seed : ∃ A : ETape B.P L, A.Valid) (h : Wiring t B.P L) : Evidence t B.P L := by
  obtain ⟨u,hu,D,E,F,h₁,h₂⟩ := tiny_triple hL
  obtain ⟨A,hA⟩ := seed
  have hH (n) : ∃ M : B.R.Bundle, M.Neutral ∧ M.rank = (u n)⁻¹ := by
    have hn : 0 ≤ (u n)⁻¹ / A.mult :=
      div_nonneg (inv_nonneg_of_nonneg (D.pos n).le) hA.mult_pos.le
    refine ⟨_, hA.neutral hn, ?_⟩
    rw [hA.rank hn, mul_div_cancel₀ _ hA.mult_pos.ne']
  choose H hH hHr using hH
  let qs := Infinite.natEmbedding Nat.Primes
  have hq (q) : ∀ᶠ n in atTop, qs n ≠ q := by
    by_cases h : q ∈ Set.range qs
    · obtain ⟨n,rfl⟩ := h
      filter_upwards [eventually_gt_atTop n] with k hk
      exact fun e => hk.ne' (qs.injective e)
    · exact Eventually.of_forall fun n e => h ⟨n,e⟩
  choose w hw using fun n => h (D.pos n) (qs n)
  obtain ⟨r⟩ := B.nonempty_home UFrame.omega (by simp [Cardinal.aleph0_le_continuum])
  obtain ⟨m,d⟩ := DiagonalAPI.diag r.p
  obtain ⟨d⟩ := d
  exact Pilot.evidence
    { u := u
      triple := ⟨D,E,F,h₁,h₂⟩
      pos := D.pos
      small := hu
      H := H
      neutral := hH
      rank := hHr
      r := qs
      escape := hq
      w := w
      good := hw
      U := UFrame.omega
      free := UFrame.omega_le_atTop
      p := r.p
      m := m
      diag := d
      br := r.prime
      hv := fun q => d.place_iff.mp ⟨r.prime q⟩
      nt := inferInstance }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
