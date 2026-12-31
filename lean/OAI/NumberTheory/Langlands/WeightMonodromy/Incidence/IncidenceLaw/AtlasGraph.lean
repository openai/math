module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Connection
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MixerGraph
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.SquareBasic

/-!
# Connections in an incidence atlas

* Pairing lemmas.
* The rank motion graph, simultaneously on a family of sides with
  two comparison partners. Both orientations (moving low or moving high).
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.IncidenceLaw

open Real Finset RankMotion

variable {V L ι κ : Type} [Fintype V] [Finite L]
variable {S : Type*} [Lattice S] [BoundedOrder S]
variable {P : Route V L} {Reg : Finset L → Prop} {a : Atlas L S}

section

variable {r : S → ℝ} (h : IncidenceLaw P r a Reg)
include h

omit [Finite L] in
lemma connected [Fintype ι] [Fintype κ]
    {Q : Meshed L ι} {U : Meshed L κ}
    (c : P.Connection Q U) (reg : Reg U.S) :
    Square r (a.low Q) (Q.lowMass P.vol) (a.high U) (U.highMass P.vol)
      (a.edge Q U) (P.weight Q U) (P.ε * P.vol) :=
  h.square c.low c.high reg c.cut

lemma pairing_low (hp : P.Regular Reg) [Fintype ι] {Q : Meshed L ι} (hq : P.LowChart Q) :
    ∃ M : Mixer (ℝ × L) r (Q.lowMass P.vol) (P.ε * P.vol),
      ∀ {κ : Type} [Fintype κ] {U : Meshed L κ}, P.Connection Q U → Reg U.S →
        M.Pairing U.region (a.low Q) (a.high U) (U.highMass P.vol)
          (a.edge Q U) (P.weight Q U) P.ε := by
  obtain ⟨M, hm⟩ := h.mixer_low hq
  exact ⟨M, fun c reg => ⟨h.connected c reg, hm c.high c.cut, c.light hp reg⟩⟩

lemma pairing_high (hp : P.Regular Reg) (hr : IsRank r) [Fintype κ]
    {U : Meshed L κ} (hu : P.HighChart U) (reg : Reg U.S) :
    ∃ M : Mixer (ℝ × L) r (U.highMass P.vol) (P.ε * P.vol),
      ∀ {ι J : Type} [Fintype ι] [Fintype J] {Q : Meshed L ι} {k : Q.Vert → J},
        P.StrongConnection Q U k → Reg Q.S →
        M.Pairing Q.region (a.high U) (groupSup k (a.low Q))
          (groupSum k (Q.lowMass P.vol))
          (fun h => groupSup k fun z => a.edge Q U z h)
          (P.highWeight Q U k) P.ε := by
  obtain ⟨M, hm⟩ := h.mixer_high hu reg
  refine ⟨M, ?_⟩
  intro _ _ _ _ Q k c hreg
  exact ⟨(h.connected c.toConnection reg).transpose.group_right hr k,
    hm c.low c.cut c.back c.strong k c.coh, c.light_high hp hreg⟩

end

variable [Ranked S]
variable {A : Type} [Fintype A] [Nonempty A]
variable {idx : A → Type} [∀ i, Fintype (idx i)]
variable [Fintype ι] [Fintype κ]
variable {ε b : ℝ}

variable (h : IncidenceLaw P rk a Reg)
variable (bot : rk (⊥ : S) = 0) (top : rk (⊤ : S) = P.vol)
variable (hp : P.Regular Reg) (hε : 6 * P.ε ≤ ε) (hε' : ε ≤ 1)
variable (hb : Fintype.card A ≤ b)
include h bot top hp hε hε' hb

theorem graph_high
    (U : ∀ i, Meshed L (idx i))
    {Q : Meshed L ι} {Q' : Meshed L κ}
    {J J' : Type} [Fintype J] [Fintype J']
    {k : Q.Vert → J} {k' : Q'.Vert → J'}
    (disj : Disjoint Q.region Q'.region)
    (main : ∀ i, P.StrongConnection Q (U i) k)
    (spare : ∀ i, P.StrongConnection Q' (U i) k')
    (reg : ∀ i, Reg (U i).S) (hr : Reg Q.S) (hr' : Reg Q'.S)
    {v : ∀ i, (U i).Vert → S} (sub : ∀ i z, v i z ≤ a.high (U i) z)
    (detect : ∀ i, P.vol - rk (univ.sup (v i)) ≤ ε * P.vol) :
    Graph ε b (fun i : Σ i, (U i).Vert => v i.1 i.2)
      (fun i => P.highProb Q (U i.1) k i.2) := by
  refine mixer_graph (v := v) (w := fun i => P.highWeight Q (U i) k)
    bot top hp.ε_pos.le hε hε' hb disj
    (groupSup k (a.low Q)) (groupSup k' (a.low Q')) ?_
  intro i
  have rank : IsRank (rk (α := S)) := ⟨rk_mono, rk_sup_add_rk_inf, bot⟩
  obtain ⟨M, hm⟩ := h.pairing_high hp rank (main i).high (reg i)
  exact ⟨_, _, M, sub i, detect i, (hm (main i) hr).pairs, _, (hm (spare i) hr').pairs⟩

/-- Low orientation (here taking the full low observations for the test). -/
theorem graph_low
    (Q : ∀ i, Meshed L (idx i))
    {U : Meshed L ι} {U' : Meshed L κ}
    (disj : Disjoint U.region U'.region)
    (main : ∀ i, P.Connection (Q i) U) (spare : ∀ i, P.Connection (Q i) U')
    (reg : Reg U.S) (reg' : Reg U'.S) :
    Graph ε b (fun i : Σ i, (Q i).Vert => a.low (Q i.1) i.2)
      (fun i => P.lowProb (Q i.1) U i.2) := by
  refine mixer_graph (v := fun i => a.low (Q i)) (w := fun i => P.weight (Q i) U)
    bot top hp.ε_pos.le hε hε' hb disj (a.high U) (a.high U') ?_
  intro i
  obtain ⟨M, hm⟩ := h.pairing_low hp (main i).low
  refine ⟨_, _, M, fun _ => le_rfl, ?_, (hm (main i) reg).pairs, _, (hm (spare i) reg').pairs⟩
  have herr := (abs_le.mp ((h.connected (main i) reg).left.error univ)).1
  rw [(main i).lowGood.sum_lowMass] at herr
  have he : P.ε ≤ ε := by linarith only [hp.ε_pos, hε]
  linarith only [herr, mul_le_mul_of_nonneg_right he hp.vol_pos.le]

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.IncidenceLaw
