module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Tax
import OAI.NumberTheory.Langlands.Settlement

/-!
# Physical widths

Uniform rounding agreement and small dust grain increments.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Vacuum Filter Finset

namespace TokensMS

/-- Actual effective width of a signed word.
Binary dust: a grain contributes minus its own positive width. -/
@[expose] public def effective (T : Tray) (A : Tokens) (c : Col) : ℝ :=
  (T.base A).width c - (∑ X ∈ T.dust A, (X.width c : ℝ))

private def net (T : Tray) (t : Token) (c : Col) :=
  width (base T t) c - ∑ X ∈ dust T t, width X c

private def Tight (T : Tray) :=
  ∀ p ∈ T, ∀ s, bonus p s ≤ thin p.draft.n ∧ bite p s ≤ thin p.draft.n

variable {I : Type} {U : UFrame I} {d : Deck U}

private theorem tight (h : d.Valid) : ∀ᶠ i in U.f, Tight (d.tray i) := by
  have a (r) (hr : r ∈ d) (k : ℕ) :=
    diagonal (h.tempo _ hr).design k (fun n _ b g => b ≤ thin n ∧ g ≤ thin n)
      (fun n _ => ⟨_,Rat.cast_pos.mpr (thin_pos n),
        fun _ _ h => ⟨_,Rat.cast_pos.mpr (thin_pos n),fun _ k => ⟨h,k⟩⟩⟩)
  filter_upwards [(eventually_all_finset d).mpr (fun r hr =>
    (eventually_all_finset (range (r.shape.card+1))).mpr (fun k _ => a r hr k))]
    with i hi p hp s
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  rw [bonus,bite]
  exact hi r hr (page (r.ticket i) s).card
    (mem_range.mpr (Nat.lt_succ_of_le (card_le_card (fun _ m => (page_col m).1))))

variable {T : Tray} (n : T.Names)
include n

private lemma nets {A : Tokens} (a : A ⊆ T.kit.tokens) (c : Col) :
    effective T A c = ∑ t ∈ A, net T t c := by
  rw [show effective T A c = width (T.base A) c -
    ∑ X ∈ A.biUnion (dust T), width X c from rfl, base_width,sum_biUnion]
  · rw [← sum_sub_distrib]; rfl
  intro _ t _ _ h
  refine disjoint_left.mpr fun _ y z => ?_
  obtain ⟨_,m⟩ := Token.grain_nonempty (n.listed (a t)).2 y
  exact h (dust_shared y z m m).1

variable (k : Tight T)
include k

private lemma coin {t} (m : t ∈ T.kit.tokens) (c) :
    t.width c ≤ net T t c ∧ net T t c ≤ t.width c + (thin t.addr.n : ℝ) ∧
      ∀ X ∈ dust T t, width X c ≤ thin t.addr.n := by
  have tp : (0 : ℝ) ≤ thin t.addr.n := Rat.cast_nonneg.mpr (thin_pos _).le
  by_cases dry : t.Dry
  · have e : net T t c = (t.pay.width c : ℝ) := by
      simp [net,base,dust,dry.base,dry.grains,width,Badges.width]
    rw [e]
    exact ⟨Rat.cast_le.mpr (dry.lower _),by exact_mod_cast dry.upper c,by simp [dust,dry.grains]⟩
  let p := issue T t
  let F := page p t.slot
  have a : p.lane.Listed t := (n.listed m).2
  obtain ⟨G,e⟩ : ∃ G, t.kind = .dust G := by simpa [Token.Dry] using dry
  have e' : t.kind = .dust F := by rw [e,(a.dust e).1]; rfl
  let g := p.draft.grain F.card
  let z i := F.image (fun x => (Request.core t 0 i x g).badge)
  have zp : 0 < g := Rat.cast_pos (K := ℝ) |>.mp (bite_pos p t.slot)
  have zw i : width (z i) c = ray F (bite p t.slot) c :=
    width_image _ (fun _ => g) (fun _ => rfl) (fun _ => ite_eq_left zp) c
  have zi : Function.Injective z := by
    obtain ⟨x,hx⟩ := a.dust_nonempty e'
    intro i j h
    have b : _ ∈ z i := mem_image_of_mem _ hx
    obtain ⟨_,_,e⟩ := mem_image.mp (mem_of_subset (subset_of_eq h) b)
    cases Request.badge_injective e; rfl
  have d : dust T t = (range (batch p t.slot)).image z := by
    rw [dust,Token.grains,e']; rfl
  have b : width (base T t) c = ray F (bonus p t.slot) c := by
    rw [base,Token.base,e']
    apply width_image _ _ (fun _ => rfl)
    exact fun _ => ite_eq_left (Rat.cast_pos (K := ℝ) |>.mp (bonus_pos ..))
  obtain ⟨u,v⟩ := k p (n.listed m).1 t.slot
  rw [show p.draft.n = t.addr.n from a.n.symm] at u v
  have y : ∀ X ∈ dust T t, width X c ≤ thin t.addr.n := by
    rw [d]
    intro X m
    obtain ⟨_,_,rfl⟩ := mem_image.mp m
    rw [zw]
    exact ray_le v tp c
  have target : net T t c = t.width c + ray F (bonus p t.slot) c := by
    rw [net,b,d,sum_image zi.injOn]
    simp only [zw,sum_const,nsmul_eq_mul,card_range,Token.width_of_dust e']
    by_cases h : c ∈ F
    · simp only [ray,h,(page_col h).2,ite_true,and_self,batch_bite,Rat.cast_neg,Rat.cast_one]
      exact (sub_eq_add_neg ..).trans (add_comm ..)
    · simp [ray,h]
  rw [target]
  exact ⟨le_add_of_nonneg_right (ray_nonneg (bonus_pos ..).le c),
    add_le_add le_rfl (ray_le u tp c),y⟩

omit k n

/-- Uniform aggregate discrepancies negligible through an entire deck.
At once bounds widths of individual negative grains (absolute
value: given positive width of the grain). Thus upward nominal
rounding and convergence to rational labels apply to actual
effective widths too. -/
public theorem effective_small (h : d.Valid) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ A, A ⊆ (d.kit i).tokens → ∀ c : Col,
      A.width c ≤ effective (d.tray i) A c ∧
      effective (d.tray i) A c ≤ A.width c + ε ∧
      ∀ X ∈ (d.tray i).dust A, (X.width c : ℝ) ≤ ε := by
  filter_upwards [tight h,h.slack.eventually (ge_mem_nhds hε)]
    with i k s A a c
  have n := h.tray_names i
  rw [nets n a,Tokens.width,Rat.cast_sum]
  have v : (∑ t ∈ A, (thin t.addr.n : ℝ)) ≤ ε := by
    rw [← Rat.cast_sum]
    exact (Rat.cast_le.mpr (Tokens.slack_mono a)).trans s
  refine ⟨sum_le_sum (fun _ t => (coin n k (a t) c).1), ?_, ?_⟩
  · apply le_trans _ (add_le_add le_rfl v)
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ t => (coin n k (a t) c).2.1
  · intro X m
    obtain ⟨_,t,g⟩ := mem_biUnion.mp m
    refine ((coin n k (a t) c).2.2 _ g).trans (le_trans ?_ v)
    exact single_le_sum (f:=fun t : Token => (thin t.addr.n : ℝ)) (fun _ _ => Rat.cast_nonneg.mpr (thin_pos _).le) t

/-- Thus Before inequalities (in particular for permanent marker)
mean gaps in scanning speed for all physical badges. -/
public theorem lags {A B} (h : T.kit.Before A B)
    {t u : Token} (a : t ∈ A) (b : u ∈ B)
    {j k} {x y} (hx : x ∈ t.allBadges j) (hy : y ∈ u.allBadges k) :
    T.lags x y := by
  obtain ⟨_,_,_,_,rfl⟩ := Token.all_core hx
  obtain ⟨_,_,_,_,rfl⟩ := Token.all_core hy
  exact Tray.lags_core (h _ a _ b)

/-- Realize every rational label, after any countable list of uses. -/
public theorem firewood {x : Roster I} {F} (h : x.Decks d F)
    {r} (m : ManyRoles U r) {A : ℕ → I → Tokens}
    (s : ∀ k, BatchSpare U (A k)) (a : ∀ k, ∀ᶠ i in U.f, A k i ⊆ (x.kit i).tokens)
    {w : Col → ℚ} (label : F.supports w) :
    ∃ B, Usage U x.kit F r B ∧ HasWidth U F B w ∧
      (∀ᶠ i in U.f, (B i).width = w) ∧
      ∀ k, ∀ᶠ i in U.f, (x.kit i).Before (A k i) (B i) ∧ Disjoint (A k i) (B i) := by
  obtain ⟨_,v,u,p⟩ := h.wellStocked.inflating.buffered_cover a s
  obtain ⟨B,y,g⟩ := h.leading.refill m.has v (.of_forall u) (Wallet.const h.growing label)
  have e := g.mono fun _ i => i.2.2
  refine ⟨_,y,(Approaches.const label).congr (e.mono fun _ h => h.symm),e,fun k => ?_⟩
  filter_upwards [p k,g] with i p g
  have t := g.1.mono p (Subset.refl _)
  exact ⟨t,t.disjoint⟩

open Classical in
/-- Dust or mark tokens. -/
@[expose] public def nonsteps (A : Tokens) :=
  A.filter fun t => ¬ ∃ k, t.kind = .step k

/-- Count uplift only on non-steps. -/
public theorem effective_nonsteps (h : d.Valid) :
    ∀ᶠ i in U.f, ∀ A, A ⊆ (d.kit i).tokens → ∀ c : Col,
      A.width c ≤ effective (d.tray i) A c ∧
      effective (d.tray i) A c ≤ A.width c +
        ∑ t ∈ nonsteps A, (thin t.addr.n : ℝ) := by
  classical
  filter_upwards [tight h] with i k A a c
  have n := h.tray_names i
  rw [nets n a, Tokens.width, Rat.cast_sum]
  refine ⟨sum_le_sum (fun _ t => (coin n k (a t) c).1), ?_⟩
  rw [nonsteps, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  split
  · exact (coin n k (a ht) c).2.1
  · rename_i e
    obtain ⟨_, e⟩ := not_not.mp e
    have dry : t.Dry := by simp [Token.Dry, e]
    rcases dry.width_cases with eq|⟨_,_,_,m⟩
    · simp [net,base,dust,dry.base,dry.grains,width,Badges.width,eq]
    · rw [e] at m
      cases m

end TokensMS

end OAI.NumberTheory.Langlands.LatticeModifications
