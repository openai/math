module

public import OAI.NumberTheory.RankCircuits.PF.Menu
public import OAI.NumberTheory.RankCircuits.PF.Reservoir

/-!
# Games from listings

We use dates t=N^8, lots scaled down by N^6, η=N^(-4).
A listing is just a finite family of menus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


def N (n : ℕ) : ℝ := n + 1
def date (n : ℕ) : ℕ := (n+1)^8
def η (n : ℕ) : ℝ := (N n ^ 4)⁻¹
def κ (n : ℕ) : ℝ := N n ^ 6

@[scoped cash_rule rhs] lemma Npos (n) : 0 < N n := by cash unfold [N]
@[scoped cash_rule rhs] lemma date_pos (n) : 0 < date n := by cash unfold [date]
@[scoped cash_rule rhs] lemma ηpos (n) : 0 < η n := by cash unfold [η]
@[scoped cash_rule rhs] lemma κpos (n) : 0 < κ n := by cash unfold [κ]

lemma large_N : Tendsto N atTop atTop :=
  tendsto_atTop_mono (fun n => by cash unfold [N]) tendsto_natCast_atTop_atTop

lemma large_date : Tendsto date atTop atTop :=
  (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp (tendsto_add_atTop_nat 1)

lemma date_eq (n) : (date n : ℝ) = N n ^ 8 := by cash unfold [N,date]

lemma log_date (n) : log (date n) ≤ 8 * N n := by
  rw [date_eq, Real.log_pow]
  cash [Real.log_le_sub_one_of_pos (Npos n)]

lemma small_η : Tendsto η atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp large_N).inv_tendsto_atTop


def phase (C : Chart S) (c : ℝ) (n : ℕ) : Temp C.P :=
  ⟨min (max 0 (c / date n)) C.P.μ, le_min (le_max_left ..) C.P.μpos.le, min_le_right ..⟩

lemma phase_eventually (C : Chart S) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, (phase C c n).val = c / date n := by
  have t : Tendsto (fun n => c / (date n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large_date)
  filter_upwards [t.eventually (ge_mem_nhds C.P.μpos)] with n hn
  dsimp [phase]
  rw [max_eq_right (by cash),min_eq_left hn]

lemma phase_zero (C : Chart S) (n) : phase C 0 n = C.P.frozen :=
  Subtype.ext (by simp [phase,Market.frozen,C.P.μpos.le])

lemma phase_pos (C : Chart S) {c : ℝ} (hc : 0 < c) (n) : 0 < (phase C c n).val := by
  dsimp [phase]; exact lt_min ((show 0 < c / (date n:ℝ) from by cash [date_pos n]).trans_le
    (le_max_right ..)) C.P.μpos

structure Listing (S : Scene) (K : Type) [Field K] where
  I : Type
  [fintype : Fintype I]
  menu : I → Menu S K

attribute [instance] Listing.fintype

variable (C : Chart S) (n : ℕ)

def Card.stock (g : Card S K) : Bundle C.Site K :=
  (g.rate / κ n) • lot (dpack ((g.round (date n)).lay.map (C.name ∘ g.site))
    (g.round (date n)).nonzero (g.round (date n)).integral)


def Menu.game (m : Menu S K) : Game C.Site K (Option m.I) where
  lot a := a.elim 0 (fun i => (m.card i).stock C n)
  nn := by
    rintro (_|i)
    · exact le_rfl
    · exact smul_nonneg (div_nonneg (m.card i).pos.le (κpos n).le) (lot_nn _)
  score a := (a.elim m.floor (fun i => (m.card i).score (date n))) / κ n

namespace Listing
variable (l : Listing S K)

abbrev Acts := (i : l.I) → Option (l.menu i).I

instance : Fintype l.Acts := Fintype.ofFinite _

def game : Game C.Site K l.Acts where
  lot a := ∑ i, ((l.menu i).game C n).lot (a i)
  nn _ := Finset.sum_nonneg (fun i _ => ((l.menu i).game C n).nn _)
  score a := ∑ i, ((l.menu i).game C n).score (a i)

def empty : Listing S K := ⟨Empty, Empty.elim⟩

def pay (c : ℝ) : Listing S K := ⟨l.I,fun i => (l.menu i).pay c⟩

lemma pay_lot (c : ℝ) : ((l.pay c).game C n).lot = (l.game C n).lot := rfl

end Listing


abbrev LocalPrice (C : Chart S) (a : Air K) (c : ℝ) (n : ℕ) :=
  QPrice C.Site a.v a.na (c / date n)

abbrev Air.State (a : Air K) (S : Scene) (c : ℝ) := PF.State S a.v a.na c

abbrev Air.Rep (a : Air K) (S : Scene) (c : ℝ) := PF.Rep S a.v a.na c

variable (a : Air K) {c : ℝ}

def Air.mark (p : LocalPrice C a c n) : a.State S c :=
  ⟨date n,date_pos n,p.pull C.name⟩

lemma Menu.reward (m : Menu S K) (p : LocalPrice C a c n) (j) :
    κ n * (m.game C n).reward (a.ticket p) j = m.action a.σ (a.mark C n p) j := by
  cases j with
  | none =>
    simp only [Game.reward,game,Option.elim_none,map_zero,action]
    cash
  | some i =>
    simp only [Game.reward,game,Option.elim_some,action,Card.stock,map_smul,Air.ticket_pack,
      smul_eq_mul,Card.play,Round.cost,Air.mark]
    rw [QPrice.pull_real,← Layout.map_comp]
    cash

lemma Listing.play (l : Listing S K) (p : LocalPrice C a c n) :
    κ n * (l.game C n).play (a.ticket p) = ∑ i, (l.menu i).play a.σ (a.mark C n p) := by
  have he (j) : κ n * (l.game C n).reward (a.ticket p) j =
      ∑ i, (l.menu i).action a.σ (a.mark C n p) (j i) := by
    simp_rw [← Menu.reward]
    simp only [Game.reward,game,map_sum,← Finset.mul_sum, Finset.sum_add_distrib]

  choose b hb using fun i => Finite.exists_max ((l.menu i).action a.σ (a.mark C n p))
  apply le_antisymm
  · rw [← le_div_iff₀' (κpos n)]
    refine ciSup_le (fun j => (le_div_iff₀' (κpos n)).mpr ?_)
    rw [he]
    exact Finset.sum_le_sum fun i _ => Menu.le_play ..
  · apply le_trans _ (mul_le_mul_of_nonneg_left ((l.game C n).le_play _ b) (κpos n).le)
    rw [he]
    exact Finset.sum_le_sum fun i _ => ciSup_le (hb i)

/-- Auxiliary format majorization, with date already chosen. -/
lemma Card.format_date (g : Card S K) :
    ∃ B, ∀ᶠ n in atTop, fmt (g.round (date n)).X ≤ B * N n := by
  obtain ⟨d,hd⟩ := g.format
  refine ⟨|d| * 8, ?_⟩
  filter_upwards [large_date.eventually hd] with n hn
  have h := Real.log_nonneg (by cash [date_pos n] : 1 ≤ (date n : ℝ))
  rw [fmt]
  cash [log_date n,|d| * log (date n)]

lemma Listing.small (l : Listing S K) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ j,
      bulk ((l.game C n).lot j) ≤ B * (N n / κ n) := by
  have one (m : Menu S K) (i : Option m.I) :
      ∃ B, ∀ᶠ n in atTop, bulk ((m.game C n).lot i) ≤ B * (N n / κ n) := by
    cases i with
    | none => exact ⟨0, .of_forall fun _ => by simp [Menu.game]⟩
    | some i =>
      obtain ⟨d,h⟩ := (m.card i).format_date

      refine ⟨(m.card i).rate * d, ?_⟩
      filter_upwards [h] with n hn
      simp only [Menu.game,Option.elim_some,Card.stock,map_smul,smul_eq_mul,bulk_pack]
      cash [(m.card i).pos,(m.card i).rate / κ n]
  choose g hg using fun (j : l.Acts) i => one (l.menu i) (j i)
  obtain ⟨b,hb⟩ := (Set.finite_range fun j => ∑ i, g j i).bddAbove
  refine ⟨|b|, abs_nonneg _, eventually_all.mpr fun j => ?_⟩
  filter_upwards [eventually_all.mpr (hg j)] with n hn
  simp only [game,map_sum]
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((hb (Set.mem_range_self j)).trans (le_abs_self _)) (by cash)

/-- Scores to pay to compensate height for a warm mode:
c times the bill at infinity, none at finite. -/
def compRate : Place K → ℝ → ℝ
  | .arch _ => id
  | .fin _ => fun _ => 0

lemma Listing.compensate (l : Listing S K) (w : Place K) (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, ∀ j,
      (phase C c n).val * (warm w).height (phase C c n) ((l.game C n).lot j) +
        (l.game C n).score j ≤ ((l.pay (compRate w c)).game C n).score j := by
  have menu (m : Menu S K) (j : Option m.I) : ∀ᶠ n in atTop,
      (phase C c n).val * (warm w).height (phase C c n) ((m.game C n).lot j) +
      (m.game C n).score j ≤ ((m.pay (compRate w c)).game C n).score j := by

    cases j with
    | none => exact .of_forall fun _ => by simp [Menu.game,Menu.pay]
    | some i =>
      filter_upwards [large_date.eventually (m.card i).arch,phase_eventually C hc] with n hn hk
      let r := (m.card i).round (date n)
      simp only [Menu.game,Menu.pay,Card.pay,Option.elim_some,Card.stock,map_smul,
        smul_eq_mul,Air.height_pack,hk]
      let v w := ((warm w).session (phase C c n)).ht ((warm w).σ ∘ r.tensor)
      have est w b (h : ∀ x, (warm w).v ((warm w).σ (r.tensor x)) ≤ exp b) : v w ≤ b :=
        ((warm w).session _).ht_le ((warm w).nz r.nonzero) h
      cases w with
      | arch σ =>
        have high := est (.arch σ) _ (hn σ)
        dsimp only [compRate,id]
        rw [← mul_assoc]
        apply (add_le_add (mul_le_mul_of_nonneg_left high
          (by cash [(m.card i).pos,date_pos n])) (le_rfl)).trans
        apply le_of_eq
        have h1 := (m.card i).pos
        have h2 := κpos n
        have h3 : 0 < (date n : ℝ) := by cash [date_pos n]
        field_simp
        ring
      | fin e =>
        have high := est (.fin e) 0 fun x => by
          rw [Real.exp_zero]
          exact finEmb_norm_le_one e.2 ⟨_,r.integral x⟩
        dsimp only [compRate]
        cash [(m.card i).pos,date_pos n]
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_all.mpr fun i => menu (l.menu i) (j i)] with n hn
  simp only [game,pay,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hn i

end OAI.NumberTheory.RankCircuits.PF
