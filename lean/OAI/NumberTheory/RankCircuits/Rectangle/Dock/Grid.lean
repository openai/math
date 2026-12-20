/- Changed for OAI.NumberTheory.EllipticRank: geometric layer -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.BowGrid
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Slack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

lemma crate_cover {k d : ℕ} (h : (P.e X.j : ℤ) * k + d ≤ (P.e X.j : ℤ) * X.m) :
    X.ghost ⊓ P.O ≤ P.crate k d := by
  have u : P.e X.j * k + d ≤ P.e X.j * X.m := by exact_mod_cast h
  have l : k ≤ X.m := le_of_mul_le_mul_left (by omega) (P.e_pos X.j)
  have e : d ≤ P.e X.j * (X.m-k) := by rw [Nat.mul_sub]; omega
  intro a ha
  obtain ⟨x,rfl⟩ := P.mem_O.mp ha.2
  have v := (P.atX_ι_zero X.clean).mp (P.mem_I.mp ha.1)
  rw [P.crate_ι]
  apply Ideal.mem_of_dvd _ v
  apply box_mono dvd_rfl (pow_dvd_pow P.U e)
  rw [pow_mul]
  exact box_pow (P.X_in X.j) (by dsimp; omega)
end Cabin
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def grid (i : ℕˢ) (d : z.Pulse p) (K : z.soil p) :=
  z.stroke 4 ◃ K ⊔ (z.ballast i ◃ K ⊔ z.gust d ◃ K)

lemma grid_mono (i) (d : z.Pulse p) : Monotone (z.grid i d) :=
  fun _ _ l => sup_le_sup (Wind.mono _ l) (sup_le_sup (Wind.mono _ l) (Wind.mono _ l))

lemma grid_le (i) (d : z.Pulse p) (K) : z.grid i d K ≤ K :=
  sup_le (z.gust_le ..) (sup_le (z.ballast_le_nat ..) (z.gust_le ..))

lemma grid_plain (i) (d : z.Pulse p) (s) :
    z.grid i d (z.plain s) = z.ghost s ⊔ z.grid i d z.earth := by
  rw [plain_eq]
  simp only [grid,Wind.sup,ghost_wind]
  ac_rfl

lemma grid_ghost (i : ℕˢ) (d : z.Pulse p) (s)
    (h : ∀ c : z.Cell p, c.Lit s →
      z.fare p i + c.height (d c) * c.pitch s ≤ z.ask p s) :
    (z.bow s.a s.b).Sends (z.ghost s ⊓ z.earth) (z.grid i d z.earth) := by
  intro c x hx
  by_cases hc : c ∈ z.fog s.a s.b
  · rw [bow,z.prune_on hc]; rw [Cell.fog_lit] at hc
    apply Land.Holds.mono _ le_sup_right
    refine (point_mem c).mp ?_ x hx
    specialize h c hc
    rw [←c.score_tempo s,←c.score_nat,←c.score_add,←hc.score_m,c.score_le] at h
    astd with h
    simp only [lane_reduce,zpow_natCast]
    exact (c.room s).crate_cover h
  · rw [bow,z.prune_off hc]; simp

lemma rim_grid (i : ℕˢ) (d : z.Pulse p) :
    z.rim i ⊔ z.gust d ◃ z.stock = z.raise (z.grid i d z.earth) := by
  unfold rim stock raise
  rw [Wind.sup,←sup_assoc,sup_of_le_left ((z.gust_le ..).trans le_sup_left),sup_assoc,
    Wind.swap (z.gust d),← Wind.sup,wall,sup_comm (z.ballast _ ◃ _),sup_assoc]
  rfl

lemma ghost_pull_bow {s} {K L : z.soil p} (h : z.ghost s ≤ L) (l : K ≤ L) :
    (z.bow s.a s.b).pull K ≤ L := by
  rw [Land.le_iff]; intro c x hx
  by_cases hc : c ∈ z.fog s.a s.b
  · rw [Rod.holds_pull,bow,z.prune_on hc] at hx; exact hx.mono l
  · exact (z.ghost_all (Cell.fog_lit.not.mp hc) x).mono h

variable {s : Slot} (hs : z.sea ≤ z.stroke 8 ◃ z.plain (p := p) s)

include hs

lemma sea_grid (i) (d : z.Pulse p) :
    z.sea ≤ z.stroke 2 ◃ z.grid i d (z.plain s) := by
  refine le_trans ?_ ((z.stroke 2).mono le_sup_left)
  rw [← Wind.mul, ← stroke_add]
  exact hs.trans (z.stroke_anti (by norm_num) _)

lemma pull_grid (i) (d : z.Pulse p) :
    (z.bow s.a s.b).pull (z.raise (z.grid i d z.earth)) ≤
    z.stroke 2 ◃ z.grid i d (z.plain s) := by
  refine z.ghost_pull_bow ?_ (sup_le (z.sea_grid hs ..)
    ((z.stroke 2).mono (by rw [grid_plain]; exact le_sup_right)))
  rw [grid_plain,Wind.sup,ghost_wind]; exact le_sup_left

lemma stock_grid (i : ℕˢ) (d : z.Pulse p)
    (h : ∀ c : z.Cell p, c.Lit s →
      z.fare p i + c.height (d c) * c.pitch s ≤ z.ask p s) :
    (z.stroke 2 ◃ z.grid i d (z.plain s)) ⊓ z.stock ≤
    (z.bow s.a s.b).pull (z.raise (z.grid i d z.earth)) := by
  rw [Rod.pull_iff,stock,raise,inf_comm,sup_inf_assoc_of_le _ (z.sea_grid hs ..),
    inf_comm,←Wind.inf]
  refine z.raise_send (z.bow_sends ..) ?_
  rw [grid_plain,sup_comm,sup_inf_assoc_of_le _ (z.grid_le ..)]
  exact (z.bow_sends ..).sup (z.grid_ghost i d s h)

end Params
end OAI.NumberTheory.RankCircuits.Square
