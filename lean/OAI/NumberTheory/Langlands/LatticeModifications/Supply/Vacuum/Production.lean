module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Tray.Sync.Forward

/-!
# Vacuum production
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {F : Face} {r : I → RateCard} {c : ∀ i, Cost (N i)}
    {w : ∀ i, Weave (N i) Badge} {v : (Col → ℝ) → ℝ} {V : Album}

def dialSettings (j : Job) (p : Budget) (n : ℕ) : Settings :=
  ⟨j.t, j.L, j.Lpos, (p.e/3)/(3*n+1), by have := p.positive; positivity⟩

variable [Couple] [ColKit] [RotorKit.{0,0}]

lemma production (ne : F.Nonempty) {T : Tray} {θ : V.Θ}
    (vol : ∀ x, 0 ≤ x → F.supports x → V.total F x = v x)
    (j : Job) (p : Budget) (e : p.e ≤ j.e) (g : p.gap F.slots.card ≤ j.e)
    {n} (card : T.card ≤ n)
    (t : (dialSettings j p n).Tuned T F (V.vol θ))
    (f : Forecast V F T j.L θ p)
    (slack : (T.kit.tokens.slack : ℝ) ≤ 1)
    (o : Oracle U (T.shelf F) j.t r c w (V.vol θ))
    (s : ∀ᶠ i in U.f, Stock T.badges (c i) (w i)) :
    ∀ᶠ i in U.f,
      Checks T.kit F (r i).scale (T.weaveBook (w i)) (c i) v j.R (5*j.e) j.d j.η j.count ∧
      Slim T F (r i).scale (c i) (w i) j.R p.M j.e := by
  let d : Road U N (dialSettings j p n) T F := ⟨_,t,c,r,w,s,o⟩

  have l : (3*T.card+1)*(dialSettings j p n).δ ≤ p.e/3 := by
    change _ * ((p.e/3)/(3*n+1)) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (p.e/3)]
    exact mul_le_mul_of_nonneg_left
      (by linarith [show (T.card : ℝ) ≤ n by exact_mod_cast card])
      (by have := p.positive; positivity)
  filter_upwards [d.sonde (V.vol V.center) p l (fun b => f b),d.skim p l,s,swivel j o.joint,
    d.sorted,grip d.names d.prices ne (show 0 < 5*j.e from mul_pos (by norm_num) j.epos)]
    with i so sk a sw sorted gp
  let z : Factory T F (r i) (w i) (c i) j :=
    ⟨⟨j.L,_,p,d.names,add_le_add le_rfl slack,so⟩,a,sw,g,slack,ne,sorted⟩
  exact ⟨z.checks gp vol, slim_mono j.small e (z.slim sk)⟩

variable {D : Deck U}

lemma produced (ne : F.Nonempty) (h : Ready D F r c w v)
    (vol : ∀ x, 0 ≤ x → F.supports x → V.total F x = v x)
    {θ : I → V.Θ} (k : Tendsto θ U.f (𝓝 V.center)) (j : Job)
    (o : ∀ᶠ i in U.f, Oracle (D.epoch.inn i) ((D.tray i).shelf F)
      j.t r c w (V.vol (θ i))) {M : ℝ} (m : Ceiling V F j.L M) :
    ∀ᶠ i in U.f,
      Checks (D.kit i) F (r i).scale ((D.tray i).weaveBook (w i)) (c i) v
        j.R (5*j.e) j.d j.η j.count ∧
      Slim (D.tray i) F (r i).scale (c i) (w i) j.R M j.e := by
  obtain ⟨p,rfl,u,e,g⟩ := plan j F m.1
  apply D.epoch.eventually_iff.mpr
  filter_upwards [o,h.valid.sync,D.epoch.eventually_iff.mp h.stock,
      (dialSettings j p D.card).tuned h.valid h.covers V,
      forecast h.valid k p m u,h.valid.slack.eventually (gt_mem_nhds one_pos)]
    with i oracle sync stock tuned f z
  have s : ∀ᶠ l in (D.epoch.inn i).f, Stock (D.tray i).badges (c l) (w l) := by
    filter_upwards [stock,sync] with l a t; rwa [t.badges]
  have card : (D.tray i).card ≤ D.card := card_image_le

  filter_upwards [production ne vol j p e g card (tuned _) f z.le oracle s,sync]
    with l a t
  rw [← t.book]
  exact ⟨t.checks a.1,t.slim a.2⟩

theorem makeVacuum : VacuumKit where
  positive := by
    intro I U N _ D F r c w v ne h
    obtain ⟨V,θ,t,vol,k,o⟩ := h.traces
    refine ⟨h.continuous, ?_⟩
    intro R ε d epos dpos
    let j : Job := ⟨max R 1,ε/5,d,t,by positivity,by positivity,dpos⟩
    obtain ⟨M,m⟩ := ceiling V F j.L
    refine ⟨j.η,j.ηpos,j.count,?_⟩
    rw [show ε = 5*j.e by change _ = 5*(ε/5); ring]
    exact (produced ne h vol k j o m).mono fun _ a => checks_mono (le_max_left ..) a.1

theorem makeSlim : SlimKit where
  slim := by
    intro I U N _ D F r c w v ne h R
    obtain ⟨V,θ,t,vol,k,o⟩ := h.traces
    obtain ⟨M,m⟩ := ceiling V F (max R 1 + max R 1 + 1)
    refine ⟨M,lt_of_lt_of_le one_pos m.1,?_⟩
    intro ε epos
    let j : Job := ⟨max R 1,ε,1,t,by positivity,epos,one_pos⟩
    exact (produced ne h vol k j o m).mono fun _ a => slim_mono (le_max_left ..) le_rfl a.2


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
