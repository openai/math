module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop.Pedal
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore

/-! Projection step for pressure, using transfer estimates. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop

open Analysis.Langlands
open Pitch _root_.Filter

private lemma square {S : Static} {A} (X Y : Screen S) (hx : X.rank = 1) (hy : Y.rank = 1)
    (x : X.Flag A) (y : Y.Flag A) (d : S.Flag A) {m : ℝ} (hm : 1024 ≤ m)
    (hn : dist y 0 ≤ m^220) (hn' : dist x 0 ≤ dist y 0 + 1/m^1001)
    (hp : y.pair (Y.play d) ≤ x.pair (X.play d) + 1/m^1001) :
    dist x (X.play d) ^ 2 ≤ dist y (Y.play d) ^ 2 + 1/m^5 := by
  simp only [← Score2.pairing_eq, pairing] at hp
  have n (Z : Screen S) (h : Z.rank = 1) : dist (Z.play d) 0 = dist d 0 := by
    rw [← Z.play_zero, Screen.dist_play, h, one_mul]
  rw [n _ hx, n _ hy] at hp
  have e : 2*dist y 0 * (1/m^1001) + (1/m^1001)^2 + 2*(1/m^1001) ≤ 1/m^5 := by
    growth [hm, hn, dist_nonneg (x := y) (y := 0)]
  have k := pow_le_pow_left₀ dist_nonneg hn' 2
  rw [add_sq] at k
  linarith only [hp,e,k]

variable {I : Type} {U : UFrame I} {s : Frame U}

private lemma pocket {x y : I → ℝ} (h : s.CostLE (U.cls x) (U.cls y)) :
    ∀ᶠ i in U.f, x i ≤ y i + 1/(s i).M^1001 := by
  growth unfold [Frame.CostLE, Frame.M] [h, s.huge]

private lemma purse {x y : I → ℝ}
    (h : s.CostLE (U.cls x) (U.cls y + 1/s.M^600)) :
    ∀ᶠ i in U.f, x i ≤ y i + 1/(s i).M^500 := by
  growth unfold [Frame.CostLE, Frame.M] [h, s.huge]

private lemma deposit {x y : I → ℝ} (h : ∀ᶠ i in U.f, x i ≤ y i + 1/(s i).M^600) :
    s.CostLE (U.cls x) (U.cls y + 1/s.M^600) := by
  growth unfold [Frame.CostLE, Frame.M] [h, s.huge]

variable {g : I → Geo} {o : ∀ i, Organ (g i)} {a : ∀ i, (o i).Stop}
variable {S : Set Nat.Primes} {b : I → ℝ} {n : I → ℕ} {H : I → Box}
variable {z : ∀ i, (g i).F.board.Flag (a i).next}
variable {r : I → ℝ} {w : Nat.Primes → ℝ} {d : ℝ}
variable (tr : s.Transfer S w d r H (fun i => (a i).pulse (s i)) (fun i => (a i).y) z)
include tr

private lemma echo_port :
    ∀ᶠ i in U.f, ∀ {C} (p : Port (a i).next C) (k : C.Gate C),
      portMotion (g i).F.board.toRack (z i) p k ≤
        portMotion ((a i).stage (H i)).toRack ((a i).input (s i) (H i)) p k + 1/(s i).M^1001 := by
  let W (i) := Σ C, Port (a i).next C × C.Gate C
  have ne (i) : Nonempty (W i) := ⟨⟨_, .refl _, .refl _⟩⟩
  have e : ∀ᶠ i in U.f, ∀ c : W i, portMotion _ (z i) c.2.1 c.2.2 ≤
      portMotion _ ((a i).input (s i) (H i)) c.2.1 c.2.2 + 1/(s i).M^1001 :=
    U.eventually_forall.mpr fun c =>
      pocket (tr.port (fun i => (c i).2.1) (fun i => (c i).2.2))
  exact e.mono fun _ h C p k => h ⟨C,p,k⟩

variable (hs : ∀ᶠ i in U.f, 1024 ≤ (s i).M ∧ (o i).Sound (s i) S ∧ (g i).F.SlotLaw)
variable (hp : ∀ᶠ i in U.f, (a i).Pedal (s i) (b i) (n i))
variable (hh : s.High H)
variable (td : s.Tame fun i => (o i).d)
variable (sd : s.Soft r fun i => (o i).d)
include hs hp hh td sd

private lemma echo_lo :
    ∀ᶠ i in U.f, ∀ l, (s i).Low l →
      ((a i).step (z i)).lo l ≤ (a i).lo l + 1/(s i).M^500 := by
  have : Nonempty Box := ⟨H hs.exists.choose⟩
  refine U.eventually_forall.mpr fun L => Ultrafilter.eventually_imp.mpr fun hl => ?_
  have em : Moderate s.M (1/s.M^600) := by growth [s.m_huge]
  have ep : 0 ≤ 1/s.M^600 := by growth [s.m_huge]
  refine purse (tr.motion _ _ (fun i => (o i).pluckAt (a i).p)
    (fun i => (o i).pluckAt (a i).port) _ hl td sd ep em ?_)
  intro t ht
  apply deposit
  filter_upwards [hs, hp, hh, hl, ht] with i h p hi low u
  obtain ⟨m, j, -⟩ := h
  refine ((a i).crossing j ?_ p.calm (p.size m) low hi _ u).trans (add_le_add le_rfl ?_)
  · growth [m]
  · growth [p.count m, m]

omit tr hs hp hh td sd in
private lemma duo {S : Static} {A B} (T : Thermal S) (X Y : Screen S) (p : Port A B)
    (x : X.Flag B) (y : Y.Flag B) {m : ℝ} (hm : 1024 ≤ m)
    (h : y.pair (Y.play (T.tag p 1)) ≤ x.pair (X.play (T.tag p 1)) + 1/m^1001)
    (k : y.pair (Y.play (T.tag p (-1))) ≤ x.pair (X.play (T.tag p (-1))) + 1/m^1001) :
    toll T X p x ≤ toll T Y p y + 1/m^2 := by
  have g : 2*(1/m^1001) ≤ 1/m^2 := by growth [hm]
  unfold toll debit
  linarith only [g,h,k]

lemma echo (hz : s.Activated g (fun i => ((n i : ℝ)+1)*b i + b i) z)
    (tb : s.Tame fun i => (a i).back)
    (t₁ : s.Tame fun i => (o i).T.tag (a i).port 1)
    (t₂ : s.Tame fun i => (o i).T.tag (a i).port (-1)) :
    ∀ᶠ i in U.f, (a i).Echo (s i) (b i) (n i) (H i) (z i) := by
  filter_upwards [hs, hp, hz, pocket tr.norm, pocket (tr.pairing _ tb),
    pocket (tr.pairing _ t₁), pocket (tr.pairing _ t₂),
    echo_port tr, echo_lo tr hs hp hh td sd]
    with i h p zed norm back hot cold port lo
  obtain ⟨m, j, gs⟩ := h
  refine ⟨zed, ?_, ?_, port, fun hl => lo _ hl⟩
  · exact square (g i).F.board ((a i).stage (H i)).toScreen gs.board_rank
      ((gs.slot_rank _).mpr (box_mass_pos ..)) _ _ (a i).back m
      (p.norm_input m j gs _) norm back
  · exact duo (o i).T (g i).F.board ((a i).stage (H i)).toScreen (a i).port
      (z i) _ m hot cold

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop
