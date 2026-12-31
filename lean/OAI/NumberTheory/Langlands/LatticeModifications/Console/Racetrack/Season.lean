module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Trial.Annual

/-!
# Multi-year uniformity
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console.Racetrack
open Supply Filter

variable [GenerationAPI]
variable {I : Type} {U : UFrame I}
variable {B : I → Bench} {W : I → Heart} {R : ∀ i, Graded (B i).N Grade}
variable {e : ∀ i, (B i).Eye (W i)} {S : ∀ i, Screen (R i) (e i)}
variable {F : Face} {K : I → Kit} {s : I → Scale}
variable {m : I → Marker} {z : I → Grade} {σ : ∀ i, (B i).N}
variable {stock tips : (∀ i, (S i).H.C) → Prop}
variable (h : Racetrack U S F K s m z σ stock tips)
include h

private theorem budgeting {n : ℕ} (T : I → Trial n)
    (p : ∀ j, ∃ τ : ∀ i, (B i).N,
          Staked U S (fun i => Pkt.atom ((T i).v j) (τ i)) ∧
            ∀ᶠ i in U.f, (B i).rank (τ i) = 1 / (s i).unit ((T i).bank.mark j)) :
    ∃ Bnd, 0 ≤ Bnd ∧ ∀ᶠ i in U.f, ∀ j,
      Budgeted (S i) ((T i).v j) ((s i).unit ((T i).bank.mark j)) Bnd := by
  choose τ staked rank using p
  choose C bound using fun j => (staked j).paid
  refine ⟨∑ j, |C j|, Finset.sum_nonneg (fun _ _ => abs_nonneg _),
    eventually_all.mpr fun j => ?_⟩
  filter_upwards [h.live,(staked j).funded,rank j,bound j] with i hi a b c
  exact Budgeted.mk' hi.1 _ _ _ ((s i).unit_pos _) a b c
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)))

omit h [GenerationAPI] in
private theorem numbers (r : ℕ) (L : ℝ) {ε η : ℝ} (e : 0 < ε) (y : 0 < η) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 2*δ ≤ η ∧ (r+1 : ℕ) * (2*δ) ≤ ε/2 ∧ L ≤ N * δ := by
  have n : 0 < ((r+1 : ℕ) : ℝ) := by positivity
  let m := min η (ε/2/(r+1 : ℕ))
  have d : 0 < m/2 := by unfold m; positivity
  obtain ⟨N,h⟩ := exists_nat_gt (L / (m/2))
  refine ⟨_,N,d,?_,?_,(div_le_iff₀ d).mp h.le⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]
    exact min_le_left ..
  · rw [mul_div_cancel₀ _ two_ne_zero, ← le_div_iff₀' n]
    exact min_le_right ..

theorem season (D : Finset (∀ i, (S i).H.C)) (hd : ∀ Y ∈ D, tips Y)
    (X : ∀ i, (S i).H.C) {L : ℝ}
    (hx : ∀ᶠ i in U.f, len (W i).C ((S i).E (.atom (z i) (σ i)) (X i)) ≤ L)
    {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ (ι : Type) (_ : Fintype ι) (cell : ι → ∀ i, (S i).H.C) (Bnd : ℝ),
      (∀ j, stock (cell j)) ∧ ∀ᶠ i in U.f,
        let E := (S i).E (.atom (z i) (σ i))
        (∃ f : Mor (bipro fun j => cell j i) (X i), shortfall (E.map f) ≤ ε) ∨
        ∃ (src dst : AF (S i).H.C (W i).C) (a : AT src dst),
          (src.Exact ∧ ∀ Y, len (W i).C (src Y) ≤ Bnd * len (S i).H.C Y) ∧
          (dst.Exact ∧ ∀ Y, len (W i).C (dst Y) = len (W i).C (E Y)) ∧
          ε/2 ≤ shortfall (a.app (X i)) ∧ ∀ Y ∈ D, bill (a.app (Y i)) ≤ c := by
  obtain ⟨M,trials⟩ := h.trials D hd
  obtain ⟨_,p⟩ := h.positive
  have k : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨d,dpos,rebate⟩ := p.rebate' (h.live.mono fun _ l => l.1.tallies) k.le (div_pos hc k)
  obtain ⟨margin,mpos,tryBank⟩ := trials _ (lt_min k dpos)
  obtain ⟨η,ηpos,r,reb⟩ := rebate margin mpos
  obtain ⟨T,good,tip,picks,pr⟩ := tryBank (r+1) (Nat.succ_pos r)
  obtain ⟨Bnd,bpos,budget⟩ := h.budgeting T pr
  obtain ⟨δ,N,ds,m1,m2,m3⟩ := numbers r L he ηpos
  refine ⟨Fin (r+1) × Fin N, inferInstance,
    fun j i => (S i).jack ((T i).v j.1), Bnd, fun j => picks j.1, ?_⟩
  filter_upwards [reb,good,(eventually_all_finset _).mpr tip,budget,h.live,h.target,hx]
    with i rebate good tip budget live target x
  have rate : (T i).Rates F (K i) (m i) (z i) (s i) (R i) (e i) M (c / max M 1) η :=
    ⟨h.face,_,_,_,_,_,good,rebate,le_max_left ..,min_le_left ..,min_le_right ..,Nat.le_succ _⟩
  rcases (T i).annual (S i) rate live.1 live.2.1 live.2.2 bpos budget
    target.1 (σ i) target.2 ds m1 m2 (X i) ((sub_le_self _ he.le).trans (x.trans m3))
    with a|⟨s,t,p,s1,s2,big,small⟩
  · exact Or.inl a
  · refine Or.inr ⟨s,t,p,s1,s2,big,fun Y hY => ?_⟩
    obtain ⟨x,y,b,j⟩ := tip Y hY
    rw [← y]
    exact (small x j).trans ((mul_le_mul_of_nonneg_right
      (b.trans (le_max_left M 1)) (div_pos hc k).le).trans
        (mul_div_cancel₀ _ k.ne').le)

end OAI.NumberTheory.Langlands.LatticeModifications.Console.Racetrack
