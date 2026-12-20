module

public import OAI.NumberTheory.RankCircuits.W.Slope
public import OAI.NumberTheory.RankCircuits.WAPI

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum.World
open Set Filter Topology W
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α : Type}
  {w w' : World S p α} {l : WLabel S} {j : ℤ} {h d e : ℝ}

lemma clears_accepts (hj : l.Ready p j h d) (f) (i) :
    w.M.Clears l.F l.U 1 h d (D^[i] (w.proj l.F l.U f)) ↔ l.Accepts w.N f j h d i := by
  let t := (p.val:ℝ)^j
  have ht : 0 < t := Model.scale_pos _ _
  let x := D^[i] (w.proj l.F l.U f)
  have val : w.x.eval ((WLabel.sensorWord p l.F l.U l.cell i j).map f) = ghost j x := by
    have v := WLabel.eval_word p (w.map f) l.F l.U l.cell i j
    rw [proj_map] at v
    rw [← w.x.eval_map]
    exact v
  simp only [WLabel.Accepts,WLabel.test,Meets,N,Model.Symbol.eval,val]


  have eq (V : Set l.F.M) (hv : IsCell V) (sub : V ⊆ l.U) (b : ℝ)
      (hb : ∀ q ∈ V, b ≤ h + q.fst*d) :
      Deep 1 b (w.M.wact.e l.F V x) ↔
        ‖w.M.act.e l.F (t • V) (ghost j x)‖ ≤ Real.exp (-(t*b)) := by
    rw [← w.M.ghost_e l.F hv]
    rcases V.eq_empty_or_nonempty with rfl|⟨q,hq⟩
    · simp [w.M.wact.empty,(Real.exp_pos _).le]
    have ht' := (mul_le_mul_of_nonneg_left (hb q hq) ht.le).trans (hj _ (sub hq))
    simp [t,deep_succ,high_ghost ht']
  constructor
  · intro hx V sub hv b hb
    obtain ⟨V,rfl⟩ : ∃ W, t • W = V := ⟨t⁻¹ • V,smul_inv_smul₀ ht.ne' _⟩
    change IsCell (t • V) at hv
    have hv' : IsCell V := by simpa [inv_smul_smul₀ ht.ne'] using hv.smul (inv_pos.mpr ht)
    have sub' : V ⊆ l.U := fun q hq =>
      (smul_mem_smul_set_iff₀ ht.ne' _ _).mp (sub (smul_mem_smul_set hq))
    have g : ∀ q ∈ V, b/t ≤ h + q.fst*d := by
      intro q hq
      rw [div_le_iff₀' ht,mul_add,← mul_assoc,mul_comm _ d]
      exact hb (t • q) (smul_mem_smul_set hq)
    rw [← mul_div_cancel₀ b ht.ne',← eq _ hv' sub' _ g]
    exact hx V hv' sub' _ g


  · intro hx V hv sub b hb
    refine (eq _ hv sub _ hb).mpr (hx _ (smul_set_mono sub) (hv.smul ht) _ ?_)
    rintro _ ⟨q,hq,rfl⟩
    have g := mul_le_mul_of_nonneg_left (hb q hq) ht.le
    rw [mul_add,← mul_assoc,mul_comm _ d] at g
    exact g

lemma hit_accepts (hj : l.Ready p j h d) (f) :
    w.Hit l h d f ↔ ∀ i < l.k, l.Accepts w.N f j h d i := by
  rw [Hit, Model.clears_iff l.cell l.pos]
  simp only [← clears_accepts hj]
  rfl


lemma Shift.shear (hs : w.Shift w' e) {F : Frame S} {U : Set F.M} (hb : HBd U)
    {v : Word S (Cp p) α} {g : ℝ → ℝ} (hv : Meets w.N v F U g) :
    Meets w'.N v F U (fun r => g r - e*r) := by
  intro V sub hV b ht
  have cl : IsClosed {c : ℝ | w'.N (v.cut F V hV) ≤ Real.exp (-c)} :=
    isClosed_le continuous_const (by fun_prop)
  apply cl.mem_of_tendsto (f:=id) (b:=𝓝[<] b) nhdsWithin_le_nhds
  refine mem_of_superset self_mem_nhdsWithin ?_
  intro c (hc : c < b)
  obtain ⟨ε,hε,he⟩ := mul_cont e (show 0 < (b-c)/2 by linarith)
  refine w'.M.act.mesh F hV (hb.mono sub) (w'.x.eval v) hε
    (fun z => ‖z‖ ≤ Real.exp (-c)) (by simp [(Real.exp_pos _).le])
    (fun _ _ h h' => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')) ?_
  intro X hX sx _ a ha
  let r := a*e + (b-c)/2

  have est := hs F X hX (hb.mono (sx.trans sub)) r
    (fun q hq => by dsimp [r]; linarith [abs_lt.mp (he _ _ (ha q hq))]) v
  have ineq := hv X (sx.trans sub) hX (c+r)
    (fun q hq => by dsimp [r]; linarith [abs_lt.mp (he _ _ (ha q hq)),ht q (sx hq)])
  refine est.trans ((mul_le_mul_of_nonneg_left ineq (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma Shift.carry_hit (hs : w.Shift w' e) {f} (hf : w.Hit l h d f) :
    w'.Hit l h (d-e) f := by
  obtain ⟨j,hj,hj'⟩ := ((WLabel.eventually_ready p l h d).and
    (WLabel.eventually_ready p l h (d-e))).exists
  rw [hit_accepts hj] at hf
  rw [hit_accepts hj']
  intro i hi
  specialize hf i hi
  simp only [WLabel.Accepts,WLabel.test] at hf ⊢
  simpa only [sub_mul, ← add_sub_assoc] using
    hs.shear (l.pos.hBd.smul (Model.scale_pos p j)) hf

end OAI.NumberTheory.RankCircuits.Spectrum.World
