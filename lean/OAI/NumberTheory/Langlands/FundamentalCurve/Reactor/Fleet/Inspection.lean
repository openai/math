module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.City
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Audit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Contact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


structure Fleet (σ : Bool) (β cost : ℝ) (Y : Book) where
  S : Set (State Test₂)
  basin : Basin σ β S
  e : Form Test₂
  price : e (x σ+dummy) (y σ) = cost
  r : ℕ → ℝ
  ε : ℕ → ℝ
  high : Tendsto r atTop atTop
  low : Tendsto ε atTop (𝓝 0)
  d : ∀ i, Desk σ Y S e (r i ^ 2) (ε i)

variable {σ : Bool} {β cost : ℝ} {Y : Book}

lemma Fleet.audit (f : Fleet σ β cost Y) (m : Market σ Y) :
    ∃ (l : Filter ℕ) (_ : l.NeBot), ∃ s ∈ f.S,
      s.e = f.e ∧ Audit l f.d s := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have un : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have e : Tendsto (fun i => (f.d i).s.e) u (𝓝 f.e) := by
    simp only [Desk.fixed]
    exact tendsto_const_nhds
  have b : ∀ᶠ i in (u : Filter ℕ), (f.d i).s.w (A σ) ≤ 2 * Desk.safety σ Y f.e := by
    filter_upwards [(f.low.mono_left un).eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact (f.d i).bound m (sq_nonneg _) hi.le
  obtain ⟨s,h⟩ := state_ul_limit ST.cone (.of_forall fun i => (f.d i).legal) e
    tendsto_const_nhds (ST.a σ) b
  exact ⟨u,inferInstance,s,
    f.basin.closed.mem_of_tendsto h (.of_forall fun i => (f.d i).mem),
    tendsto_nhds_unique ((State.e_cont.tendsto s).comp h) e,
    ⟨m,h,f.high.mono_left un,f.low.mono_left un⟩⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {h : Ω → Pay}

theorem Fleet.settlement (f : Fleet σ β cost (incomeBook μ h))
    (hi : ∀ U, Integrable (fun ω => h ω U) μ)
    (hd : ∀ ω, h ω dummy = 0)
    (pos : MemLp (fun ω => max (h ω (A σ)) 0) 2 μ)
    (neg : MemLp (fun ω => max (-h ω (B σ)) 0) 2 μ) :
    Price β σ μ h cost := by
  obtain ⟨l,ln,s,hs,se,a⟩ := f.audit (City.market hi pos neg)
  have lg := f.basin.graded.legal hs
  have L2 (U) : MemLp (fun ω => h ω U) 2 μ := by
    have aux {V} (v : V ∈ interior ST.K) :=
      City.L2 hi V (lt_of_le_of_lt (a.credit v) ENNReal.ofReal_lt_top).ne
    obtain ⟨c,_,v⟩ := ST.cone.big (ST.a σ) U
    refine (((aux (ST.a σ)).const_mul c).sub (aux v)).ae_eq ?_
    exact .of_forall fun ω => by simp
  refine ⟨a.mean,L2,?_⟩
  have it (U V) : Integrable (fun ω => h ω U * h ω V) μ :=
    (L2 U).integrable_mul (L2 V)
  let F : Form Test₂ := ⟨fun U V => ∫ ω, h ω U * h ω V ∂μ, {
    sym := by intros; exact integral_congr_ae (.of_forall fun _ => mul_comm ..)
    add := by intros; simp_rw [map_add,add_mul]; rw [integral_add (it ..) (it ..)]
    smul := by intros; simp_rw [map_smul,smul_eq_mul,mul_assoc,integral_const_mul]
  }⟩
  have val U : F U U = (liquid ((incomeBook μ h).bill U)).toReal := by
    rw [City.value hi _ (L2 U)]
    simp_rw [sq]
    rfl
  have le U (u : U ∈ interior ST.K) : F U U ≤ s.w U := by
    rw [val,← ENNReal.toReal_ofReal (lg.w_pos U)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (a.credit u)
  have c := f.basin.contact hs F le
    (le_antisymm (by rw [val]; exact a.debit) (le _ (ST.a σ)))
  rw [se,f.price] at c
  simp_rw [sq]
  rw [integral_sub (it ..) ((it ..).const_mul _),integral_const_mul]
  apply le_trans c
  exact sub_le_sub (le_of_eq (integral_congr_ae (.of_forall fun _ => by simp [hd]))) le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
