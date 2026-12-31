module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issue
public import OAI.ArithmeticGeometry.Langlands.Pack.Corner
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issuer.Wins
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Probes

/-!
# Asymmetric corner
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands
open Pack Logic.Langlands.Pulse Real

section
variable [Scope] {M : Mission} {d : ℕ}
  {T : ∀ [Tick], ℝ} (h : Huge (glim T))

include h

private lemma stride_fee {m : HR} (e : glim T ≺ₙ m) :
    Negligible (glim (slow T)) (glim (stride T) / m) := by
  apply (slow_stats h).2.moderate.of_negligible
  rw [div_eq_mul_inv]
  exact moderate_self.mul_negligible ((negligible_inv e.ne_zero).mpr
    ((stride_gap h).mono_right e.le.moderate).not_moderate)

/-- Tiny displacement supports ignoring the load at the far endpoint. -/
private lemma tiny (C : ℝ) (d : ℕ) {f : ∀ [Tick], ℝ}
    (n : Negligible (glim T).exp (glim f)) :
    Often (f ≤ exp (-(C + d*T))) := by
  have a : glim (C + d*T) ≼ₙ glim T := by
    rw [glim_add,glim_mul]
    refine LeO.add ?_ ?_
    · exact (limited_std C).trans h.2.le
    · exact (limited_std d).mul_leO (leO_of_abs_le le_rfl)
  have b := (n.mul_moderate (moderate_ex h a)).infinitesimal
  pulse [(b.lt zero_le_one).le]
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact id

variable [CornerAPI]

private lemma result {B : ∀ [Tick], Box ℝ} {N j : ∀ [Tick], ℕ}
    {θ c : ∀ [Tick], ℝ} {E : ∀ [Tick], Finset Nat.Primes} {p : ∀ [Tick], Nat.Primes}
    (i : Issuer M)
    (v : Often B.Valid)
    (g : glim T ≺ₙ glim B.m)
    (mod : Moderate (glim (slow T)) (glim (B.m/T)))
    (fee : Negligible (glim (slow T)) (glim (c/B.m)))
    (small : Negligible (glim (slow T)) (glim (mass E)))
    (negl : Negligible (glim T).exp (glim (|θ| * N)))
    (data : Often (B.err ≤ c ∧
      0 < N ∧ log N ≤ B.m ∧ θ ≠ 0 ∧ |θ| ≤ 1 ∧
      (∀ q ∈ band 0 (cutoff T), Near B c (M.value d q 1)) ∧
      (∀ q ∈ band (T-10) (T+10), q ∉ E →
        B.Small (4 * B.m) c (M.value d q 1) (shortSet N θ)) ∧
      0 < j ∧ T = tau p j)) :
    ∃ r : ∀ [Tick], ℝ, Negligible (glim (slow T)) (glim (r/B.m)) ∧
      Often (B.Thin (4*B.m) r (M.value d p j) (shortSet N θ)) := by
  obtain ⟨clk,s,e,tr⟩ := pick_season h (slow_stats h).1
    ((slow_stats h).2.trans (stride_gap h)).moderate
  let t : ∀ [Tick], Ticket := ⟨T,stride T,B,c,p,j,.short N θ⟩
  have st := ((stride_small s).lt h.pos.le).le
  have valid : Often (t.Valid M d) := by
    pulse [st,v,data,(negl.infinitesimal.lt zero_le_one).le,tiny h (M.constant d) d negl]
      with st v data b k
    obtain ⟨sl,n,ln,hne,-,-,-,jpos,q⟩ := data
    exact ⟨v,sl,le_rfl,st,⟨jpos,q.ge⟩, Bonus.short_good v n ln hne b,
      Or.inr fun _ => (Bonus.short_le n _).trans k⟩
  have round : Round M d t True (glim (slow T)) := by
    refine ⟨s,valid,by simp,fun _ => ?_,by rw [e]; exact moderate_self,g,?_⟩
    · have mb : Moderate rate (glim (B.m/T)) :=
        between.moderate.trans (by rw [e]; exact mod)
      rw [glim_div] at mb
      have a := mb.mul tr.moderate
      rw [div_mul_cancel₀ _ h.pos.ne'] at a
      exact a
    · have std := stride_fee h g
      convert (fee.add std).add ((limited_std d).moderate.mul_negligible std) using 1
      pulse
      change ((c + stride T + d*stride T) / B.m) = _
      ring
  change Landed M d t _
  refine i.one round ?_ ?_ E (by rw [e]; exact small) ?_
  · pulse [data] with a; exact a.2.2.2.2.2.1
  · pulse [st,data] with st a
    exact st.trans a.2.2.2.2.2.2.2.2.le
  · pulse [data] with a
    intro q z
    obtain ⟨-,-,-,-,-,-,g,-,tz⟩ := a
    refine g q (mem_band.mpr ?_)
    change log q.val ∈ Set.Icc _ _
    change T = t.z at tz
    constructor <;> linarith only [tz,abs_le.mp z]

end

theorem Issuer.pack_corner [CornerAPI] {M : Mission} (i : Issuer M) (d : ℕ) :
    Pack.Corner (M.value d) := by
  intro I U T B N θ E c p j k D r mod fee small or data
  obtain no|negl := or
  · specialize no 2
    norm_num at no
  let : Scope := ⟨I,U⟩
  obtain ⟨cost,f,w⟩ := result (T:=T Tick.val) (B:=B Tick.val) (N:=N Tick.val)
    (θ:=θ Tick.val) (E:=E Tick.val) (c:=c Tick.val)
    (p:=p Tick.val) (j:=j Tick.val) (d:=d)
    r.big i r.valid r.time mod fee small negl data
  exact ⟨fun x => @cost ⟨x⟩,f,w⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
