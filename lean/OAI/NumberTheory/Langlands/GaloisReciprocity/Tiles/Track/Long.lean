module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issue
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Land
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Schedule
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Probes
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Postage.Postal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.OnRoad

/-!
# Long-edge chain of comparison gaps
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse Pack Real

section
variable [Scope] [Clock]

private lemma road {o : ∀ [Tick], Arena} {L : ∀ [Tick], Mill}
    {T x : ∀ [Tick], ℝ} {E : ∀ [Tick], Finset Nat.Primes}
    {P : ∀ [Tick], Nat.Primes → Prop}
    (post : Postage L o.toStops T E)
    (hp : Often (∀ p ∈ source T, p ∉ E → P p))
    (h : Often (OnRoad T E x)) : Road o L P x := by
  intro s b c w d g
  refine post.route (by pulse; exact w) ?_ ?_ ?_
  · pulse [h] with hx; rwa [d]
  · simp only [d]; exact g
  · intro p h
    pulse [hp,h] with f mem
    exact f p (Finset.mem_sdiff.mp mem).1 (Finset.mem_sdiff.mp mem).2

variable [CornerAPI] {M : Mission}

private lemma post_run (i : Issuer M)
    {t : ∀ [Tick], Ticket} (r : Round M M.d t False base)
    (span : Often (t.span = t.T)) (sym : Often (t.D = t.W.carrier))
    {E : ∀ [Tick], Finset Nat.Primes}
    (small : Negligible base (glim (mass E / t.T)))
    (hp : Often (∀ p ∈ source t.T, p ∉ E →
      Near t.W t.cost (M.value M.d p 1))) :
    Landed M M.d t base := by
  apply i.redeem r
  intro L c aim C A D J _ _ Q ε _ hs f _
  let o : ∀ [Tick], Arena := t.arena M M.d
  have thin : Often (t.Δ ≤ t.T/8) := by
    pulse [((limited_std 8).mul_ltO (stride_small r.toSeason)).lt r.time.pos.le] with h
    change stride t.T ≤ _; linarith
  have post : Postage L o.toStops t.T E := by
    refine ⟨aim.loaded,?_,?_,?_,?_,?_⟩
    · pulse [(limited_std 200).lt r.time] with g; exact g.le
    · pulse [c.tall,thin] with h le; exact h.trans (exp_le_exp.mpr le)
    · pulse [c.threshold,thin] with h le; linarith
    · pulse [c.good,thin] with h le
      intro p hp
      have : t.T/8 ≤ log p.val := (mem_band.mp hp).1
      exact h p (by linarith)
    · convert small.mul_moderate (limited_std ((1/10:ℝ)⁻¹)).moderate using 1
      pulse; rw [div_eq_mul_inv]; rfl
  have near : Often (∀ p ∈ source t.T, p ∉ E → o.near p) := by
    pulse [hp,wide_good i.good (stride_huge r.time),thin] with h good le
    intro p hp he
    exact ⟨good p ((show stride t.T-2 ≤ t.T/8 by
      change t.Δ-2 ≤ _; linarith).trans (mem_band.mp hp).1), h p hp he⟩
  have tiny : Often (∀ p ∈ source t.T, p ∉ E → o.small p) := by
    pulse [near,sym] with h e
    intro p hp he
    obtain ⟨g,n⟩ := h p hp he
    exact ⟨g,show t.W.Small _ _ _ t.D from e.symm ▸ n⟩
  have lo : Often (0 ≤ o.z) := aim.gap
  have hi : Often (o.z ≤ t.T) := by pulse [r.valid] with v; exact v.shot.2
  have : Often (∃ a b, OnRoad t.T E (b-a) ∧ OnRoad t.T E (1-a) ∧
      OnRoad t.T E (0-a) ∧ OnRoad t.T E (b- -o.z)) := by
    pulse [post.large,lo,hi] with g l u
    exact exists_onRoad E g l u
  obtain ⟨a,h⟩ := this.choose
  obtain ⟨b,k⟩ := h.choose
  have ha : Often (|a| ≤ o.span) := by
    pulse [k,span] with g e
    change _ ≤ t.span
    rw [e]
    exact abs_le.mpr (by constructor <;> linarith only [g.2.2.1.1,g.2.2.1.2.1])
  have hb : Often (|b| ≤ o.span) := by
    pulse [k,span,lo,hi] with g e l u
    change _ ≤ t.span
    rw [e]
    exact abs_le.mpr (by constructor <;> linarith only [g.2.2.2.1,g.2.2.2.2.1,l,u])
  exact hs.direct f aim
    (Road.pier o aim.loaded ha hb
      (road post near (by pulse [k] with g; exact g.2.1))
      (road post near (by pulse [k] with g; exact g.2.2.1))
      (road post tiny (by pulse [k] with g; exact g.2.2.2)))
    (Road.jump o aim.loaded ha hb (road post near (by pulse [k] with g; exact g.1)))

end

variable [CornerAPI] {M : Mission}

section
variable [Scope]

omit [CornerAPI] in
private lemma late {T : ∀ [Tick], ℝ} (h : Huge (glim T))
    {x y z : HR} (a : Infinitesimal x) (b : Infinitesimal y) (c : Infinitesimal z) :
    ∃ _ : Clock, Season T ∧ Negligible base x ∧ Negligible base y ∧ Negligible base z := by
  obtain ⟨clk,s,n⟩ := slow_season h ((a.abs.add b.abs).add c.abs)
  refine ⟨clk,s,n.mono ?_,n.mono ?_,n.mono ?_⟩ <;>
    exact leO_of_abs_le (le_trans (by linarith [abs_nonneg x,abs_nonneg y,abs_nonneg z]) (le_abs_self (|x|+|y|+|z|)))

private lemma transfer (i : Issuer M)
    {T c : ∀ [Tick], ℝ} {B : ∀ [Tick], Box ℝ} {E : ∀ [Tick], Finset Nat.Primes}
    {p : ∀ [Tick], Nat.Primes} {j : ∀ [Tick], ℕ}
    (big : Huge (glim T)) (v : Often B.Valid)
    (time : glim T ≺ₙ glim B.m) (slack : glim B.err ≺ₙ glim B.m)
    (mass : glim (Pack.mass E) ≺ₙ glim T) (fee : glim c ≺ₙ glim B.m)
    (near : Often (∀ q ∈ source T, q ∉ E → Near B c (M.value M.d q 1)))
    (shot : Often (InRange T p j)) :
    ∃ r : ∀ [Tick], ℝ, glim r ≺ₙ glim B.m ∧ Often (Pack.Thin B r (M.value M.d p j)) := by
  let t : ∀ [Tick], Ticket := ⟨T,T,B,|c|+B.err,p,j,.sym B⟩
  have cost : glim t.cost ≺ₙ glim B.m := by
    have : glim t.cost = |glim c| + glim B.err := by pulse; rfl
    rw [this]
    exact (leO_of_abs_le (abs_abs _).le).trans_lt fee |>.add slack
  obtain ⟨clk,s,money,budget,toll⟩ := late big mass.div_infinitesimal
    time.div_infinitesimal cost.div_infinitesimal
  have str : Negligible base (glim (stride T) / glim B.m) := by
    refine budget.mono ?_
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (stride_small s).le.mul (by rfl)
  have valid : Often (t.Valid M M.d) := by
    pulse [v,shot,(stride_small s).lt big.pos.le] with g q lo
    exact ⟨g,le_add_of_nonneg_left (abs_nonneg _),lo.le,le_rfl,q,Bonus.sym_good g,Or.inl q.2⟩
  have round : Round M M.d t False base := by
    refine ⟨s,valid,fun _ => ⟨rfl,?_⟩,False.elim,moderate_self,time,?_⟩
    · rw [glim_div,glim_add,add_div]
      exact budget.add toll
    · unfold Ticket.bill
      rw [glim_div,glim_add,glim_add,glim_mul,add_div,add_div,mul_div_assoc]
      exact (toll.add str).add ((limited_std M.d).moderate.mul_negligible budget)
  have hp : Often (∀ q ∈ source T, q ∉ E → Near B t.cost (M.value M.d q 1)) := by
    pulse [near,v] with h g
    intro q a b
    obtain ⟨f,n,cov⟩ := h q a b
    have le : c ≤ t.cost := (le_abs_self c).trans
      (le_add_of_nonneg_right (zero_le_one.trans g.slack))
    exact ⟨f,n.trans (exp_le_exp.mpr (add_le_add le_rfl le)),cov⟩
  obtain ⟨r,h,e⟩ := post_run i round (by pulse; rfl) (by pulse; rfl)
    (E := E) (by rw [glim_div]; exact money) hp
  rw [glim_div] at h
  exact ⟨r,(infinitesimal_div time.ne_zero).mp h.infinitesimal,e⟩

end

public theorem Issuer.pack_transfer (i : Issuer M) :
    Transfer (M.value M.d) := by
  intro I U T B h on p j shot
  obtain ⟨E,c,m,f,n⟩ := on
  let : Scope := ⟨I,U⟩
  obtain ⟨r,h,e⟩ := transfer i (T := T Tick.val) (B := B Tick.val)
    (E := E Tick.val) (c := c Tick.val) (p := p Tick.val) (j := j Tick.val)
    h.big h.valid h.time h.slack m f n shot
  exact ⟨fun x => @r ⟨x⟩,h,e⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
