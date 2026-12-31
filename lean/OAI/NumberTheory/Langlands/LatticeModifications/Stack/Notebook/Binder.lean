module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook.Prefixes
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Definable
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Choosing ordinary representatives

Given raw generic captures with small ranks and saturation witnesses in windows,
we choose occupied Pages for the ordinary library. The individual captures
are little in **local** units, so give the Covers estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook

open CategoryTheory.Langlands Combinatorics.Langlands

open Filter Topology
open scoped Ac

variable {I : Type} {X : I → Type} {E : Type*} {U : UFrame I}
variable [GenericKit.{0}] {C : E → Ac.{0}}
  [∀ e, Abel (C e)] [∀ e, TauDepth (C e)] [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)]
variable (N : Notebook C X)

def Tight (U : UFrame I) (t : Ticket X) (r : ℝ) (e : I → E)
    (K : ∀ i, Sb (gen _ (N.bundle i (e i)))) : Prop :=
  ∀ n, ∀ ε > 0, ∀ᶠ i in U.f,
    rk (K i) ≤ (r + ε) * N.unit i ∧
    ∀ x, ⟨i,x⟩ ∈ t n → gap (N.cut i (e i) x) (K i) ≤ ε * N.mass i

def Packed (U : UFrame I) (t : Ticket X) (K : N.Pages) : Prop :=
  ∀ n, ∀ ε > 0, ∀ᶠ i in U.f, ∀ e x, ⟨i,x⟩ ∈ t n →
    gap (N.cut i e x) (K i e) ≤ ε * N.mass i

private lemma tight (U : UFrame I) (t : Ticket X) (r : ℝ) :
    Definable U (X := fun i e => Sb (gen _ (N.bundle i e))) (N.Tight U t r) := by
  apply Definable.allNat
  intro n
  apply Definable.allPos
  · exact fun ε _ => Definable.internal fun i e k =>
      rk k ≤ (r + ε) * N.unit i ∧
      ∀ x, ⟨i,x⟩ ∈ t n → gap (N.cut i e x) k ≤ ε * N.mass i
  · intro a _ b h _ _ g
    exact g.mono fun i hi => ⟨hi.1.trans (by gcongr; exact (N.unit_pos i).le),
      fun x hx => (hi.2 x hx).trans (by gcongr; exact (N.mass_pos i).le)⟩

variable {N} {K : N.Pages} {t : Ticket X} {r : ℝ}

def within (K : N.Pages) (a : Picks X) (i : I) (e : E) (w : ℝ) :=
  (a i).sup fun x => genRed w (N.cut i e x ⊓ K i e)

lemma within_le (K : N.Pages) (a i e w) :
    within K a i e w ≤ N.bid a i e w ⊓ genRed w (K i e) :=
  Finset.sup_le fun _ hx => le_inf
    ((genRed_mono _ inf_le_left).trans (Finset.le_sup (f := fun x => genRed w (N.cut i e x)) hx))
    (genRed_mono _ inf_le_right)

lemma Packed.within_bid (h : N.Packed U t K) (g : Gauge U) {a} (ha : a ∈ N.arrays U t)
    (ε) (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ e, gap (N.bid a i e (g.w i)) (within K a i e (g.w i)) / N.scale g i ≤ ε := by
  obtain ⟨n,k,ha⟩ := ha
  let c := max k 1
  have cp : 0 < c := lt_max_of_lt_right zero_lt_one
  filter_upwards [ha, h n _ (div_pos hε cp)] with i hi h e
  rw [div_le_iff₀ (N.scale_pos g i)]
  calc
    _ ≤ ∑ x ∈ a i, g.w i * (ε / c * N.mass i) :=
      (gap_sup_left _ _ _).trans (Finset.sum_le_sum fun x hx =>
        (gap_anti_right (Finset.le_sup (f := fun x => genRed _ (N.cut i e x ⊓ K i e)) hx) _).trans <|
        (PointJob.scaledGap _ _ (g.pos i).le).trans (mul_le_mul_of_nonneg_left
          (by simpa [gap,← inf_assoc] using h e x (hi.1 x hx)) (g.pos i).le))
    _ = g.w i * (ε / c) * ((a i).card * N.mass i) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ g.w i * (ε / c) * (c * N.unit i) := by
      apply mul_le_mul_of_nonneg_left
      · exact hi.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (N.unit_pos i).le)
      · exact (mul_pos (g.pos i) (div_pos hε cp)).le
    _ = _ := by unfold scale; field_simp

lemma Packed.covers (h : N.Packed U t K) : N.Covers (U := U) (fun _ => t) K :=
  fun g _ ha ε he => (h.within_bid g ha ε he).mono fun i hi e =>
    (div_le_div_of_nonneg_right (gap_anti_right ((within_le ..).trans inf_le_right) _)
      (N.scale_pos g i).le).trans (hi e)

def Wins (N : Notebook C X) (U : UFrame I) (t : Ticket X) (r : ℝ) : Prop :=
  ∀ g : Gauge U, ∀ ε > 0, ∃ a ∈ N.arrays U t,
    ∀ᶠ i in U.f, ∀ e, r - ε ≤ rk (N.bid a i e (g.w i)) / N.scale g i

omit [GenericKit] in
private lemma gap_lower {L : Type*} [Lattice L] [Ranked L] (x y : L) {d : ℝ} (hd : 0 < d) :
    rk x / d - rk y / d ≤ gap x y / d :=
  (sub_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right
    (sub_le_sub_left (rk_strictMono.monotone inf_le_right) _) hd.le)

lemma Wins.lower (wins : N.Wins U t r) (hk : N.Covers (U := U) (fun _ => t) K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ e, r - ε ≤ rk (K i e) / N.unit i := by
  let g : Gauge U :=
    ⟨fun _ => 1, fun _ => one_pos, 1, one_pos, Eventually.of_forall fun _ => le_rfl⟩
  obtain ⟨a,ha,h⟩ := wins g _ (half_pos hε)
  filter_upwards [h, hk g a ha _ (half_pos hε)] with i hi hh e
  have le := (gap_lower _ _ (N.scale_pos g i)).trans (hh e)
  rw [page_rk] at le
  linarith [hi e]

/-- Attainment without clipping for the ordinary library. -/
lemma Wins.same_bid (wins : N.Wins U t r) (o : N.Occupied (U := U) (fun _ => t) K r)
    (g : Gauge U) (ε : ℝ) (pos : 0 < ε) :
    ∃ a ∈ N.arrays U t,
      ∀ᶠ i in U.f, ∀ e, rdist (N.bid a i e (g.w i)) (genRed _ (K i e)) / N.scale g i ≤ ε := by
  have q : 0 < ε / 4 := by positivity
  obtain ⟨a,ha,h⟩ := wins g _ q
  refine ⟨a,ha,?_⟩
  filter_upwards [h, o.size _ q, o.covers g a ha _ q] with i lo sz covered e
  refine rdist_four _ _ (covered e) ?_ (lo e)
  rw [page_rk]
  exact sub_le_iff_le_add'.mp (le_of_abs_le (sz e))

lemma bid_zero (N : Notebook C X) a i e : N.bid a i e 0 = ⊥ := by
  apply le_bot_iff.mp
  apply Finset.sup_le
  intro x _
  by_contra hh
  have h := rk_strictMono (lt_of_le_not_ge bot_le hh)
  rw [Sb.rk_bot, rk_genRed, max_self, zero_mul] at h
  exact lt_irrefl _ h

lemma exists_binder [Nonempty E] [U.CI] {u : Ticket X}
    (incl : ∀ n, u n ⊆ t n)
    (tight : ∀ e, ∃ k, N.Tight U t r e k)
    (wins : N.Wins U u r) :
    ∃ K, N.Packed U t K ∧ N.Occupied (U := U) (fun _ => u) K r := by
  obtain ⟨K,h⟩ := (N.tight U t r).select tight
  have packed : N.Packed U t K := fun n ε hε => U.eventually_forall.mpr
    fun e => (h e n ε hε).mono fun _ hi => hi.2
  have sm : N.Packed U u K := fun n ε hε =>
    (packed n ε hε).mono fun _ h e x hx => h e x (incl n hx)
  have cover := sm.covers
  refine ⟨K, packed, occupied ?_ cover ?_⟩
  · intro ε hε
    apply U.eventually_forall.mpr
    intro e
    filter_upwards [h e 0 ε hε, wins.lower cover ε hε] with i hi lo
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ((div_le_iff₀ (N.unit_pos i)).mpr hi.1),
      by linarith [lo (e i)]⟩
  · intro g ε pos
    obtain ⟨a,ha,h⟩ := wins g ε pos
    refine ⟨1, le_rfl, a, ha, ?_⟩
    filter_upwards [h] with i hi e
    unfold amount
    rw [mul_one, sub_self, mul_zero, bid_zero, Sb.rk_bot, zero_div, sub_zero]
    exact hi e

variable {Y Z : I → Type}
variable {M : Notebook C Y} {s : Ticket Y} {L : M.Pages} {O : Notebook C Z} {p : Ticket Z}

lemma Packed.product [Nonempty E]
    (pack : N.Packed U t K) (mer : M.Packed U s L)
    (vn : ∀ e, (N.cap e).Valid U) (vm : ∀ e, (M.cap e).Valid U)
    (j : ∀ i e, Sb (gen _ (N.bundle i e)) → Sb (gen _ (M.bundle i e)) →
      Sb (gen _ (O.bundle i e)))
    (mono : ∀ i e a b c d, a ≤ c → b ≤ d → j i e a b ≤ j i e c d)
    (mul : ∀ i e a b, rk (j i e a b) = rk a * rk b)
    (mass : ∀ i, O.mass i = N.mass i * M.mass i)
    (factor : ∀ n, ∃ m k, ∀ᶠ i in U.f, ∀ e z, ⟨i,z⟩ ∈ p n →
      ∃ x y, ⟨i,x⟩ ∈ t m ∧ ⟨i,y⟩ ∈ s k ∧
        O.cut i e z = j i e (N.cut i e x) (M.cut i e y)) :
    O.Packed U p (fun i e => j i e (K i e) (L i e)) := by
  intro n ε hε
  apply U.eventually_forall.mpr
  intro e
  obtain ⟨g,cost⟩ := (vn e).cut_le
  obtain ⟨h,fee⟩ := (vm e).cut_le
  let B := max 1 g
  let D := max 1 h
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let δ := ε / (B + D)
  have hδ : 0 < δ := div_pos hε (add_pos hb hd)
  obtain ⟨m,k,fac⟩ := factor n
  filter_upwards [fac, pack m δ hδ, mer k δ hδ, cost, fee] with i f cap adm bd wd z hz
  obtain ⟨x,y,hx,hy,hf⟩ := f (e i) z hz
  rw [hf, mass]
  let a := N.cut i (e i) x
  let b := M.cut i (e i) y
  let c := K i (e i)
  let d := L i (e i)
  unfold gap
  have incl : j i (e i) (a ⊓ c) (b ⊓ d) ≤ j i (e i) a b ⊓ j i (e i) c d :=
    le_inf (mono _ _ _ _ _ _ inf_le_left inf_le_left) (mono _ _ _ _ _ _ inf_le_right inf_le_right)
  apply (sub_le_sub_left (rk_strictMono.monotone incl) _).trans
  rw [mul, mul]
  change rk a * rk b - _ ≤ _
  have rb : rk b ≤ D * M.mass i := (wd y).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (M.mass_pos i).le)
  have ra : rk (a ⊓ c) ≤ B * N.mass i :=
    (rk_strictMono.monotone inf_le_left).trans ((bd x).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (N.mass_pos i).le))
  calc
    _ = gap a c * rk b + gap b d * rk (a ⊓ c) := by unfold gap; ring
    _ ≤ (δ * N.mass i) * (D * M.mass i) + (δ * M.mass i) * (B * N.mass i) :=
      add_le_add
        (mul_le_mul (cap _ _ hx) rb (rk_nonneg _) (mul_nonneg hδ.le (N.mass_pos i).le))
        (mul_le_mul (adm _ _ hy) ra (rk_nonneg _) (mul_nonneg hδ.le (M.mass_pos i).le))
    _ = δ * (B + D) * (N.mass i * M.mass i) := by ring
    _ = _ := by rw [show δ * (B + D) = ε from div_mul_cancel₀ _ (add_pos hb hd).ne']

end OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook
