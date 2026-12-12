module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Costs
public import OAI.NumberTheory.Transcendence.Compiler.Slots.Packing
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Compile a script slot

Here we interface the single-slot witnesses with the general slot
compiler.

* **Kit:** a compiled plan (after complexity choices).
* **Reading chart** and **input** footprint: checks of formats.
* **Good:** ready the slot with samples marked by the key.
* **Terminal:** merge kernels over instructions, for a cheap expansion
  valid across different key choices for the slot.

We apply this in growing whole-frame mode for B, proving `Trigger.Claim`
from the slot, compiler, and complexity-existence results.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Compiler Slots MatrixApprox Filter
open Fintype (card)
open PolyAction (Mon)

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {c : Costs}

structure Kit (C : Core T F) (c : Costs) where
  sc : Script T F
  len : sc.len ≤ c.B ^ 5
  tape : Tape qbar
  runs : Slot.Runs C c.B (c.A^2) c.H sc tape
  complexity : C.Complexity c.B

lemma kit_script [SlotTheorem] [Nonempty T] (C : Core T F) :
    ∃ sc, ∀ c : Costs, C.Complexity c.B → ∃ p : Kit C c, p.sc = sc := by
  obtain ⟨sc, h⟩ := SlotTheorem.script C
  refine ⟨sc, fun c hc => ?_⟩
  obtain ⟨len, h⟩ := h c.B hc
  obtain ⟨t, runs⟩ := h _ ((c.factor_le.trans c.a_le).trans c.A_sq)
  rw [← c.H_eq] at runs
  exact ⟨⟨_, len, t, runs, hc⟩, rfl⟩

lemma nonempty_kit [SlotTheorem] [Nonempty T] (hc : C.Complexity c.B) :
    Nonempty (Kit C c) := by
  obtain ⟨_, h⟩ := kit_script C
  obtain ⟨p, -⟩ := h c hc
  exact ⟨p⟩

lemma some_costs [ComplexityTheorem] (C : Core T F) (b : ℕ) :
    ∃ c : Costs, b ≤ c.B ∧ C.Complexity c.B := by
  obtain ⟨B, hB⟩ := ComplexityTheorem.finite C
  obtain ⟨c, e⟩ := Costs.exists_of_large (hB.ge.trans (le_max_right b B))
  exact ⟨c, (le_max_left ..).trans e.ge, hB.mono ((le_max_right ..).trans e.ge)⟩

lemma Costs.factor_k (c : Costs) (k : ℕ) :
    ((Slot.factor c.B * k : ℕ):ℝ) ≤ c.a * k := by
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right c.factor_le (Nat.cast_nonneg _)

private lemma mon_card (c : Costs) {V : Type} [Fintype V]
    (hV : card V ≤ 2*c.B) {k i : ℕ} (hk : 0 < k) (hi : i ≤ c.B^5) :
    (card (Mon V (width k i)):ℝ) ≤ c.a * (k:ℝ)^card V := by
  apply le_trans _ (c.width_footprint k hV)
  exact_mod_cast (Mon.card_le ..).trans (Nat.pow_le_pow_left
    (Slot.step_degree c.two_le hk hi) _)

lemma mon_spans {V : Type} (k : ℕ) :
    Spans (k-1) (Mon.val : Mon V k → _) :=
  fun a h => ⟨⟨a, h.trans (Nat.sub_le ..)⟩, rfl⟩

namespace Kit

variable (p : Kit C c) {X : ℝ} {k : ℕ}

lemma atRate (q : ℕ) (hk : 0 < k) (hX : 1 ≤ X) :
    Slot.AtRate C c.B (c.A^2) c.H (c.K X) (c.rho X) p.sc p.tape q k :=
  p.runs.works q k hk (c.sq_le_K hX) (c.rho_pos hX) (c.rho_le hX)

lemma special : p.tape.Special C.a c.H :=
  p.runs.toSpecial

def chart (hk : 0 < k) (m N : ℕ) :
    (c.scale k m N).Chart T F
      (Mon F k) (Mem T F k 0)
      (Mon F (width k p.sc.len)) (Mem T F k p.sc.len) where
  y := Mon.val
  x := Mon.val
  y' := Mon.val
  x' := Mon.val
  state := mon_spans k
  memory := mon_spans k
  degree := by
    refine ⟨width k p.sc.len, ?_, Mon.le, Mon.le⟩
    exact (Nat.cast_le.mpr (Nat.le_of_succ_le (Slot.step_degree c.two_le hk p.len))).trans
      (c.factor_k k)

lemma fits (hk : 0 < k) (m N : ℕ) :
    (c.scale k m N).Fits (card T) (card F)
      (Mon F k) (Mem T F k 0)
      (Mon F (width k p.sc.len)) (Mem T F k p.sc.len) := by
  have d := p.complexity.dim
  have f : card F ≤ 2*c.B := by omega
  have s : card (T ⊕ F) ≤ 2*c.B := by rw [Fintype.card_sum]; omega
  have H (i : ℕ) (hi : i ≤ c.B^5) :
      (card (Mem T F k i):ℝ) ≤ c.a * (k:ℝ)^(card T + card F) := by
    simpa only [Fintype.card_sum] using mon_card c s hk hi
  exact ⟨mon_card c (i:=0) f hk (Nat.zero_le _), mon_card c f hk p.len,
    H 0 (Nat.zero_le _), H _ p.len⟩

include p in
lemma input (hk : 0 < k) (m N n : ℕ) (Sh : Type) [Fintype Sh] :
    (c.scale k m N).Input (card T) (card F) (card (Fin n × Sh))
      (Fin n × St F Sh k 0) (Mem T F k 0) := by
  have cap := (Slot.vol_cap (T:=T) (F:=F) (Sh:=Sh) c.two_le hk p.len) 0 (Nat.zero_le _)
  rw [Scale.Input, Fintype.card_congr (Equiv.prodAssoc ..),
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)).trans ?_
  refine (c.vol_le p.complexity.dim Sh k m N n).trans ?_
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ c.a_ge (by decide))
    (by unfold Scale.mass; positivity)

include p in
lemma stacked_input (hk : 0 < k) (m N n idle : ℕ) (Sh : Type) [Fintype Sh] :
    (c.scale k m N).Input (card T) (card F) (card (Fin idle × Fin n × Sh))
      (Fin idle × Fin n × St F Sh k 0) (Mem T F k 0) := by
  rw [Scale.Input, Fintype.card_congr (Equiv.prodAssoc ..),
    Fintype.card_prod, Fintype.card_prod (α := Fin idle), Nat.cast_mul, Nat.cast_mul,
    Scale.mass, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (p.input hk m N n Sh) (Nat.cast_nonneg _)

end Kit

lemma closeFrom_warped {R A A' C C' M M' : Type}
    [NormedField R] [Fintype A] [Fintype A'] [Fintype C']
    [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']
    {U : Matrix (C × M') (A × M) R}
    {V : Matrix (C' × M') (A' × M) R}
    {r h : ℝ} {L : Matrix C C' R} {R' : Matrix A' A R}
    (near : Near r h U (warped L V R')) :
    CloseFrom r h U V :=
  ⟨L, R', by rw [warp_eq_kron]; exact near⟩

namespace Costs

/-- Sectors marked in a copy `ω`: those where the key matches. -/
def picked {Sh Ω : Type} (m : ℕ) (key : Sh → Ω)
    (W : Sh → T → ℂ) (ω : Ω) (i : Fin m × Sh) (w : T → ℂ) : Prop :=
  key i.2 = ω ∧ W i.2 = w

end Costs

namespace Kit

variable (p : Kit C c) {X : ℝ} {k m : ℕ}
  {Sh : Type} [Fintype Sh]

lemma ready (hk : 0 < k) (hX : 1 ≤ X) (N : ℕ)
    {W : Sh → T → ℂ} {G : Slot.Key c.B → ScriptMat T F Sh k m p.sc.len ℂ}
    (h : Slot.Ready (c.rho X * m * Slot.vol T F Sh c.B k) (c.A^2) W G) :
    ∃ key : Sh → Slot.Key c.B, ∀ ω, (c.scale k m N).Ready (p.chart hk m N)
      (Costs.picked m key W ω) (G ω) := by
  obtain ⟨key, h⟩ := h
  refine ⟨key, fun ω => Scale.ready_iff.mpr ?_⟩
  obtain ⟨D, L, R, near, small, reads⟩ := h ω
  refine ⟨Slot.display D, ?_, ?_, fun i w hi => ?_⟩
  · have cl := (closeFrom_warped near.symm).mono (c.rank_le p.complexity.dim Sh hX k m N m) le_rfl
    exact cl.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
  · exact (small.mono (le_mul_of_one_le_left (Nat.cast_nonneg _) c.a_ge)).submatrix _ _
  · exact hi.2 ▸ reads i hi.1

/-- Collect the kernels from the terminal estimates over a palette. -/
def collect (J : (ℕ → ℂ) → Slot.BlockKernel T F k p.sc.len)
    (a : Slot.Key c.B → ℕ → ℂ) :
    Slot.BlockKernel T F k p.sc.len :=
  Kernel.union (fun ω => J (a ω))

variable {J : (ℕ → ℂ) → Slot.BlockKernel T F k p.sc.len}

lemma cheap (hk : c.threshold X ≤ k) (m N : ℕ)
    (h : Slot.Cheap c.B c.H (c.K X) (c.rho X) J)
    (a : Slot.Key c.B → ℕ → ℂ) :
    (c.scale k m N).Cheap (p.collect J a) := by
  refine ⟨⟨_, c.factor_k k, Kernel.lowDeg_union (fun ω => (h (a ω)).2)⟩,
    ⟨_, ?_, add_nonneg c.a_nonneg (c.burst_nonneg X), c.log_ge hk⟩⟩
  rw [collect, Kernel.size_union, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Slot.Key c.B, Real.exp (c.burst X) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← c.depthCost_eq X]
      exact (h (a ω)).1
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (c.factor_le.trans (ExpTower.self_le_exp _))
        (Real.exp_nonneg _)

lemma ends (hX : 1 ≤ X) (m N : ℕ) {n : ℕ}
    (a : Slot.Key c.B → ℕ → ℂ) (ω : Slot.Key c.B)
    {W : Sh → T → ℂ} {G : ScriptMat T F Sh k n p.sc.len ℂ}
    (h : Slot.Ends (c.rho X * n * Slot.vol T F Sh c.B k) (c.K X) (J (a ω)) W G) :
    (c.scale k m N).Ends (card F) (c.K X * n) (p.collect J a)
      (fun i : Fin n × Sh => W i.2) G := by
  obtain ⟨D, L, R, he, near⟩ := h
  refine Scale.ends_iff.mpr ⟨Slot.display D, Expands.union (x:=ω) he, ?_⟩
  exact ((closeFrom_warped near).mono (c.rank_le p.complexity.dim Sh hX k m N n) le_rfl).trans_submatrix
    (f:=(Equiv.prodAssoc ..).symm) (j:=(Equiv.prodAssoc ..).symm) rfl

end Kit

/-! ### Growing whole-frame case -/

namespace Trigger

variable {I Sh : Type} {k m idle : ℕ}

omit [DecidableEq T] in
/-- Supplement idle positions by a jet factor; each sample in its designated copy. -/
lemma Rich.keyed (c : Costs) {Ω : Type} {W : I → Sh → T → ℂ}
    (h : Rich k m idle (fun x : I × Sh => W x.1 x.2))
    (bound : ∀ i s, ‖W i s‖ ≤ Real.exp (m/(k:ℝ)))
    (key : I → Sh → Ω) :
    (c.scale k m (idle*m)).Rich (fun z : (Ω × I) × (Fin m × Sh) =>
      Costs.picked m (key z.1.2) (W z.1.2) z.1.1 z.2) := by
  obtain ⟨D, J, _, _, f, hD, inj, resolves⟩ := h
  let g : (D × Fin m) × J → (Ω × I) × (Fin m × Sh) :=
    fun x => let y := f (x.1.1,x.2); ((key y.1 y.2, y.1), (x.1.2,y.2))
  refine ⟨_, _, inferInstance, inferInstance, g, _, ?_, ?_, fun i j => ⟨rfl,rfl⟩,
    fun i => resolves i.1, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hD
  · rintro ⟨⟨d,s⟩,j⟩ ⟨⟨d',s'⟩,j'⟩ e
    have e₁ : f (d,j) = f (d',j') := congrArg (fun x => (x.1.2,x.2.2)) e
    have e₂ : s = s' := congrArg (fun x => x.2.1) e
    cases inj e₁; cases e₂; rfl
  · exact fun _ _ d => (norm_le_pi_norm _ d).trans (bound _ _)

omit [DecidableEq T] [DecidableEq F] in
lemma fee_eq (c : Costs) (k m idle : ℕ) :
    fee T F c.A k m idle = (c.scale k m (idle*m)).fee (card T) (card F) 1 := by
  simp [fee, Costs.scale, Scale.fee]

/-- A single game obeys both tests via the whole-frame slot witnesses.
The terminal predicate uses the union kernel over copies. -/
lemma test [Fintype I] [DecidableEq I] [Fintype Sh] [DecidableEq Sh]
    (p : Kit C c) {A n : ℕ} [NeZero n] (hA : 0 < A) (hB : A ≤ c.B)
    {K N : ℝ} (hK : 1 ≤ K) (hk : c.threshold K ≤ k) (hN : 0 ≤ N)
    {X : Charts C n Sh}
    {d : I → Sh → T → ℚ} {z : I → T → ℂ}
    (hd : ∀ i, Slot.Lifts c.B 0 X (d i))
    (hz : ∀ i, ‖z i‖ ≤ Real.exp (m/N))
    (ctrl : ControlledSamples C.P c.B k N m)
    (count : card I * card Sh ≤ c.B * idle * k ^ card T)
    {g} (hg : Single (c.scale k m (idle*m)) T F g)
    {J : (ℕ → ℂ) → Slot.BlockKernel T F k p.sc.len}
    (cheap : Slot.Cheap c.B c.H (c.K K) (c.rho K) J) {α}
    (w : Slot.Works true c.B (c.A^2) (c.K K) (c.rho K) 0 k p.sc p.tape α N m J X) :
    Test A c.A (Slot.factor c.B) p.sc p.tape K k m idle g X d z := by
  have kp := c.k_pos ((c.le_threshold K).trans hk)
  have cap := c.cap_single m idle I Sh count
  have fits := p.fits kp m (idle*m)
  constructor
  · intro rich
    rw [fee_eq]
    refine ⟨α, ?_⟩
    choose key ready using fun i => p.ready kp hK (idle*m) (w.good (hd i) (hz i))
    let W := fun i s => samplePt C.P (d i s) (z i)
    have rr := rich.keyed c (W:=W)
      (fun i s => ctrl _ (fun j => ((hd i).2 s j).bound) _ (hz i)) key
    exact hg.good (pick:=fun x => Costs.picked m (key x.2) (W x.2) x.1) fits cap
      (fun x => ready x.2 x.1) rr
  · intro σ a ha W fixed close thin
    rw [fee_eq]
    have ha0 : 0 < (A:ℝ) := Nat.cast_pos.mpr hA
    have haB : (A:ℝ) ≤ c.B := Nat.cast_le.mpr hB
    refine hg.terminal (w:=fun x y => W (x.2,y.2)) fits cap (p.cheap hk m _ cheap a) ?_ ?_
    · rintro ⟨ω,i⟩
      have te := w.terminal σ (fun j => (ha ω j).trans (Real.one_le_exp (by positivity)))
        (hd i) (hz i) (W':=fun s => W (i,s))
        (fun s => (close i s).trans (Real.exp_monotone (by
          simp only [neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha0 haB)))) (fixed i)
      exact (p.ends hK m _ a ω te).mono (mul_le_mul_of_nonneg_right (c.K_ge hK) (Nat.cast_nonneg _))
    · exact (thin.mono kp ha0 (haB.trans c.B_le)).comp
        (fun z : (Slot.Key c.B × I) × Fin m × Sh => (z.1.2,z.2.2))

lemma produces [Nonempty T] [PackingPrinciple] (p : Kit C c) {A : ℕ}
    (hA : 0 < A) (hB : A ≤ c.B) :
    Produces C A c.A c.H (Slot.factor c.B) p.sc p.tape := by
  refine ⟨c.A_ge, c.A_le, Slot.factor_pos _, p.special, fun K hK => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c.threshold K))]
    with k hk D
  have hk' := (c.le_threshold K).trans hk
  have kp := c.k_pos hk'
  filter_upwards [(p.atRate 0 kp hK).whole D, eventually_ge_atTop 0,
    eventually_controlledSamples C.P (Nat.cast_nonneg c.B) (Nat.cast_pos.mpr kp)]
    with N hw hN ctrl
  have one : 1 ≤ c.B := Nat.one_le_cast.mp c.B_ge
  filter_upwards [hw, ctrl, c.eventually_valid Fintype.card_pos p.complexity.dim
    Nat.zero_lt_one one hk', eventually_gt_atTop 0] with m hw ctrl valid hm idle pos small
  have hB' := (Nat.cast_le (α:=ℝ)).mpr hB
  have le : Real.exp ((A:ℝ)*m) ≤ Real.exp ((c.B:ℝ)*m) :=
    Real.exp_monotone (mul_le_mul_of_nonneg_right hB' (Nat.cast_nonneg _))
  obtain ⟨g, hg⟩ := PackingPrinciple.single _ T F
    (valid _ (Nat.mul_pos pos hm) (c.idle_mul m (small.trans le)))
  refine ⟨g, ?_⟩
  obtain ⟨_, _, cheap, w⟩ := hw
  intro n _ Sh _ _ hs X hX ht I _ _ hi d z hd hz
  exact test p hA hB hK hk hN (fun i => (hd i).mono hB') hz ctrl
    (hi.trans (by gcongr)) hg cheap (w (hs.trans le) X hX ht)

theorem Claim.assemblyStep [SlotTheorem] [PackingPrinciple] [ComplexityTheorem] : Claim := by
  constructor
  intro T F _ _ _ _ _ C
  obtain ⟨sc, h⟩ := kit_script C
  refine ⟨sc, fun A hA => ?_⟩
  obtain ⟨c, hB, hc⟩ := some_costs C A
  obtain ⟨p, rfl⟩ := h c hc
  exact ⟨_, _, _, _, produces p (lt_of_lt_of_le (by decide) hA) hB⟩

end Trigger
end OAI.NumberTheory.Transcendence.MumfordTate.L
