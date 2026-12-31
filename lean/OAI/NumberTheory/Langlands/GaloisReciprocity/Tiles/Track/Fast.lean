module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issue
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issuer.Wins
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Probes

/-!
# Squared transfer for scalar arithmetic
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse Pack

/-- Pick a hardest prime to prove thinness at, by totality
of upward-closed sets. -/
private lemma hardest {α : Type} (S : Finset α) (thin : α → ℝ → Prop)
    (m : ∀ a, Monotone (thin a)) (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ c, thin x c → ∀ y ∈ S, thin y c := by
  classical
  induction S using Finset.induction with
  | empty => simp at hS
  | @insert x S _ ih =>
    by_cases h : ∀ c, thin x c → ∀ y ∈ S, thin y c
    · refine ⟨x, Finset.mem_insert_self .., fun c hx y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact h c hx y hy
    push Not at h
    obtain ⟨c,hx,y,hy,h⟩ := h
    obtain ⟨z,hz,e⟩ := ih ⟨y,hy⟩
    refine ⟨z,Finset.mem_insert_of_mem hz,fun r hr v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rcases le_total c r with t|t
      · exact m _ t hx
      · exact (h (e _ (m z t hr) y hy)).elim
    · exact e r hr v hv

section
variable [Scope] {T c : ∀ [Tick], ℝ} {B : ∀ [Tick], Box ℝ}
  (h : Huge (glim T)) (g : glim T ≺ₙ glim B.m)
  (k : glim c ≺ₙ glim (B.m * cutoff T / T))

include h g k

private lemma chain_fee :
    Negligible 1 (glim ((T / stride T) * ((c + stride T) / B.m))) := by
  suffices e : Infinitesimal (glim ((T / stride T) * ((c + stride T) / B.m))) from
    fun n => by simpa using e
  have a := k.div_infinitesimal
  convert ((limited_std 8).mul_infinitesimal a).add g.div_infinitesimal using 1
  pulse [h.pos,(stride_huge h).pos,g.ne_zero] with p q r
  unfold stride at *
  have : 0 < cutoff T := by linarith
  field_simp

variable [FrameAPI] [CornerAPI] {M : Mission}

private lemma result (i : Issuer M) (v : Often B.Valid)
    (mod : Moderate (glim T) (glim B.m))
    (a : Often (B.err ≤ c ∧ ∀ p ∈ band 0 (cutoff T), Near B c (M.value 0 p 1))) :
    ∃ r : ∀ [Tick], ℝ, glim r ≺ₙ glim B.m ∧
      Often (∀ p ∈ source T, Thin B r (M.value 0 p 1)) := by
  by_cases ne : Often ((source T).Nonempty)
  swap
  · refine ⟨0, LeO.trans_lt ?_ g, ?_⟩
    · apply leO_of_abs_le; pulse; simp
    · pulse [often_not.mpr ne] with e; exact fun _ h => (e ⟨_,h⟩).elim
  have : Often (∃ p ∈ source T, ∀ r, Thin B r (M.value 0 p 1) →
      ∀ q ∈ source T, Thin B r (M.value 0 q 1)) := by
    pulse [ne] with e
    refine hardest _ (fun p r => Thin B r (M.value 0 p 1)) ?_ e
    exact fun _ _ _ h a s hs sep =>
      (a s hs sep).trans (Real.exp_le_exp.mpr (by gcongr))
  obtain ⟨p,vp⟩ := this.choose
  obtain ⟨clk,s,bt,tr⟩ := pick_season h h moderate_self
  let t : ∀ [Tick], Ticket := ⟨T,T,B,c,p,1,.sym B⟩
  have few : 4 * glim t.Δ ≤ glim T :=
    (((limited_ofNat 4).mul_ltO (stride_small s)).lt h.pos.le).le
  have st := ((stride_small s).lt h.pos.le).le
  have room : Often (t.z + t.Δ ≤ t.span) := by
    pulse [few,vp] with f vp
    have u := (mem_band.mp vp.1).2
    change Real.log p.val ≤ _ at u
    change ((1:ℕ):ℝ) * Real.log p.val + t.Δ ≤ T
    rw [Nat.cast_one]
    linarith only [f,u]
  have valid : Often (t.Valid M 0) := by
    pulse [v,a,st,room,(stride_huge h).pos] with v a st room d
    have le : t.z ≤ t.span := by change 0 < t.Δ at d; linarith
    exact ⟨v,a.1,st,le_rfl,⟨Nat.zero_lt_succ _,le⟩,Bonus.sym_good v,Or.inl le⟩
  have full : Negligible 1 (glim ((t.T / t.Δ) * t.bill 0)) := by
    simp only [Ticket.bill,Nat.cast_zero,zero_mul,add_zero]
    exact chain_fee h g k
  have round : Round M 0 t True 1 := by
    refine ⟨s,valid,by simp,fun _ => tr.moderate.trans mod,moderate_one,g,full.mono ?_⟩
    apply leO_of_abs_le
    pulse [st,(stride_huge h).pos] with st d
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (((one_le_div d).mpr st).trans (le_abs_self _))
  obtain ⟨r,fee,land⟩ := i.chain round
    (by pulse [a] with a; exact a.2)
    (by pulse; rfl) room (bt.symm ▸ moderate_self) full
  rw [glim_div] at fee
  refine ⟨r,(infinitesimal_div g.ne_zero).mp fee.infinitesimal,?_⟩
  pulse [vp,land] with vp l
  exact vp.2 r l

end

theorem Issuer.pack_chain [FrameAPI] [CornerAPI] {M : Mission}
    (i : Issuer M) : Pack.Chain (M.value 0) := by
  intro I U T B r mod c k a
  let : Scope := ⟨I,U⟩
  obtain ⟨cost,e,w⟩ := result (T:=T Tick.val) (B:=B Tick.val) (c:=c Tick.val)
    r.big r.time k i r.valid mod a
  refine ⟨fun _ => ∅,fun x => @cost ⟨x⟩,?_,e,?_⟩
  · change glim (mass ∅) ≺ₙ glim (T Tick.val)
    apply LeO.trans_lt _ (show Huge (glim (T Tick.val)) from r.big).2
    apply leO_of_abs_le; pulse; simp [mass]
  · apply Filter.Eventually.mono w
    exact fun _ h p hp _ => h p hp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
