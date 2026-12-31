module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Blaze
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.Frac
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Retaining just a tail of the fastest chip

Provides additional workers for the auction, carrying almost all
of the nominal wage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall

/-- A reservation using only the fastest workers. -/
structure Flash (h : Hall u l) (Q : Reserve) : Prop where
  fastest : ∃ b, FastestChip u.U h.A h.r.x (Function.swap h.r.micro) b ∧
    (∀ b', b' ≠ b → Q b' = ⊥) ∧ WorkerSet.Persists (Q b)

lemma Flash.live {h : Hall u l} {Q} (g : h.Flash Q) : h.r.Live u.U Q h.A := by
  rintro j hj b' hb'
  obtain ⟨b,hb,_,pb⟩ := g.fastest
  have : j = h.j := Finset.mem_singleton.mp (h.slots ▸ hj)
  subst j
  rw [h.atSlot] at hb'
  exact hb.unique hb' ▸ pb


private def pick (P : Reserve) (b : Badge) (n : ℕ) : Reserve :=
  fun b' => if b' = b then P b ⊓ WorkerSet.tail n else ⊥

omit [GenericKit] [VelocityKit] in
private lemma pick_le (P : Reserve) (b : Badge) (n : ℕ) : pick P b n ≤ P := by
  intro b'
  by_cases e : b' = b <;> simp [pick,e]

omit [GenericKit] [VelocityKit] in
private lemma pick_width (P : Reserve) (b b' : Badge) :
    Tendsto (fun n => WorkerSet.width (pick P b n b')) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => WorkerSet.width_nn _) (g := fun n : ℕ => (2^n : ℝ)⁻¹)
    (fun n => ?_) ?_
  · rw [← WorkerSet.width_tail]
    apply WorkerSet.width_mono
    unfold pick; split <;> simp
  · exact tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)


lemma exists_blaze {h : Hall u l} {P} (live : h.r.Live u.U P h.A)
    {v : ℝ} (hv : v < h.wage P) :
    ∃ x : h.Blaze, x.P = P ∧ h.Flash x.Q ∧ v < h.wage x.W := by
  obtain ⟨b,hb⟩ := h.valid.flight.fastest h.mem
  have pb := live _ h.mem _ hb
  rw [h.atSlot] at hb
  let Q := pick P b
  let W n := P \ Q n
  have apart n j i : W n j i = true → Q n j i = false := by
    change (P j i \ Q n j i) = true → _
    cases P j i <;> cases Q n j i <;> decide
  have union n : P = W n ⊔ Q n := by
    rw [sup_comm]
    exact (sup_sdiff_cancel_right (pick_le P b n)).symm
  have width j : Tendsto (fun n => WorkerSet.width (W n j)) atTop (𝓝 (WorkerSet.width (P j))) := by
    have e n : WorkerSet.width (P j) - WorkerSet.width (pick P b n j) =
        WorkerSet.width (W n j) := by
      rw [sub_eq_iff_eq_add, ← WorkerSet.width_sup (apart n j), ← Pi.sup_apply, ← union]
    simpa only [sub_zero,e] using (pick_width P b j).const_sub (WorkerSet.width (P j))
  have dab :
      Tendsto (fun n => h.r.s0.dab h.r.x (W n) h.A) atTop
        (𝓝 (h.r.s0.dab h.r.x P h.A)) :=
    tendsto_finsetSum _ fun _ _ => ((width _).const_mul _).smul tendsto_const_nhds
  have cost : Tendsto (fun n => h.wage (W n)) atTop (𝓝 (h.wage P)) := by
    simp only [wage, mono_cost _ _ _ h.slots]
    apply Tendsto.const_mul
    have e : Continuous (fun x : S.clock.Pigment → ℝ => S.clock.lenRR 0 (S.clock.bleed x)) :=
      S.clock.continuous_lenRR continuous_const S.clock.bleed.continuous_of_finiteDimensional
    exact (e.tendsto _).comp dab
  have pos : 0 < WorkerSet.width (P b) :=
    let ⟨n,_,hn⟩ := pb 0
    WorkerSet.width_pos.mpr ⟨n,hn⟩
  obtain ⟨n,hn,hn'⟩ := ((cost.eventually (lt_mem_nhds hv)).and
    ((width b).eventually (lt_mem_nhds pos))).exists
  refine ⟨⟨P,Q n,W n,union n,apart n, b,hb.1,hn'⟩, rfl, ⟨b,hb,?_,?_⟩,hn⟩
  · intro b' ne
    exact ite_eq_right ne
  · intro t
    obtain ⟨i,hi,pi⟩ := pb (max t n)
    obtain ⟨ht,hi⟩ := max_le_iff.mp hi
    exact ⟨i,ht,show pick P b n b i = true by simp [pick,pi,WorkerSet.tail,hi]⟩

end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
