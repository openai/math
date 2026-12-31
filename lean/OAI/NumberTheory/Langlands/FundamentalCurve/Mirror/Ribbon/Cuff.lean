module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Full
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Sampler

/-! Decreasing approximations to ribbon degree. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Ribbon

open Filter Topology

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] {X : C} (R : Ribbon X)

open Classical in
def pad (S : Finset DeckMod) (U : Sb X) (x : DeckMod) := if x ∈ S then U else ⊤

def cuff (d : ℤ) (u : P) (S : Finset DeckMod) (U : Sb X) :=
  R.inst.mass (d,u) (pad S U) - d*rk U

lemma cuff_anti (d u) : Antitone (R.cuff d u) := by
  intro S T h U
  simp only [cuff, sub_le_sub_iff_right]
  refine Tape.mass_le (cloud_mono ?_)
  intro x
  by_cases hx : x ∈ S
  · simp [pad,hx,h hx]
  · simp [pad,hx]

variable [Space C] [Phases] [Division] [TorsionData] [UnaryLaws] [TorsionLaws]
variable {R} (h : R.Law) {S : Finset DeckMod}

include h

open Classical in
lemma Law.cuff_step {a} (ha : red a ∉ S) (d u) :
    R.cuff d u (insert (red a) S) ≤ R.cuff (d-1) (u+a) S := by
  intro U
  let A := pad (insert (red a) S) U
  have e : Random.set A (red a) ⊤ = pad S U := by
    funext x
    by_cases hx : x = red a <;> simp [A, pad, Random.set, hx, ha]
  have hm := (h.step d u a).mass A
  rw [e, h.set_mass _ _ bot_le, gap, inf_bot_eq, rk_bot, sub_zero] at hm
  have hle : rk (R.inst.read (d,u) A (red a)) ≤ rk U :=
    rk_mono ((Ribbon.read_le _).trans_eq (by simp [A,pad]))
  unfold cuff
  rw [← hm]
  push_cast
  unfold A at *
  linarith

lemma Law.cuff_step₂ (S) (d : ℤ) :
    ∃ T, R.cuff (d+2) 0 T ≤ R.cuff d 0 S := by
  classical
  have ha : ∀ᶠ a in gen, red a ∉ S :=
    gen_red.eventually (Finset.finite_toSet S).eventually_cofinite_notMem
  have hb : ∀ᶠ a in gen, red (-a) ∉ S := by simpa using (gen_sub' 0).eventually ha
  obtain ⟨a,ha,hb,hne⟩ :=
    (ha.and (hb.and ((gen_mul two_ne_zero).eventually (gen_ne 0)))).exists
  have hni : red (-a) ∉ insert (red a) S := by
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨fun e => hne (by rw [two_mul, map_add, ← neg_eq_iff_add_eq_zero, ← map_neg]; exact e), hb⟩
  refine ⟨_, (h.cuff_step hni (d+2) 0).trans ?_⟩
  simpa [show d+2-1-1=d by omega] using h.cuff_step ha (d+2-1) (0 + -a)

lemma Law.tightens {m n : ℕ} (hle : m ≤ n) (S) :
    ∃ T, R.cuff (2*n) 0 T ≤ R.cuff (2*m) 0 S := by
  induction n, hle using Nat.le_induction with
  | base => exact ⟨_, le_rfl⟩
  | succ n _ ih =>
    obtain ⟨T,ht⟩ := ih
    obtain ⟨V,hv⟩ := h.cuff_step₂ T (2*n)
    exact ⟨V, by simpa [mul_add] using hv.trans ht⟩

omit h

omit [Phases] [Division] [TorsionData] [UnaryLaws] [TorsionLaws] in
private lemma cofinal {α β : Type} [Countable α] [Nonempty α] [Preorder β]
    (f : α → β) (ok : α → Prop)
    (h : ∀ x y, ∃ z, ok z ∧ f z ≤ f x ∧ f z ≤ f y) :
    ∃ w : ℕ → α, (∀ n, ok (w n)) ∧ Antitone (f ∘ w) ∧ ∀ x, ∃ n, f (w n) ≤ f x := by
  choose g hg hl hr using h
  obtain ⟨s,hs⟩ := exists_surjective_nat α
  let w : ℕ → α := Nat.rec (g (s 0) (s 0)) (fun n x => g x (s n))
  refine ⟨w, ?_, antitone_nat_of_succ_le (fun n => hl (w n) (s n)), ?_⟩
  · rintro (_ | n)
    · exact hg _ _
    · exact hg _ _
  · intro x
    obtain ⟨n,rfl⟩ := hs x
    exact ⟨n+1,hr _ _⟩

variable {c : ℝ} (H : R.Full c) [Random.API]
include H

lemma Full.cuff_lb (d u S U) : R.deg U ≤ ↑(R.cuff d u S U) := by
  refine (H.law.degree_le (d,u) U).trans ?_
  rw [cuff, EReal.coe_le_coe_iff]
  exact sub_le_sub (Tape.mass_le (cloud_mono (fun x => by by_cases a : x ∈ S <;> simp [pad,a]))) le_rfl

lemma Full.cuff_lt {U} {r : ℝ} (hr : R.deg U < ↑r) :
    ∃ n : ℕ, ∃ S, R.cuff (2*n) 0 S U < r := by
  obtain ⟨n,hn⟩ := ((H.lim U).comp (f := fun n : ℕ => 2*(n:ℤ))
    (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℤ)) (fun n => by omega)
      tendsto_natCast_atTop_atTop)).eventually
    (gt_mem_nhds hr) |>.exists
  let d : ℤ := 2*n
  change (↑(R.inst.mass (d,0) (fun _ => U) - d*rk U) : EReal) < ↑r at hn
  rw [EReal.coe_lt_coe_iff, sub_lt_iff_lt_add] at hn
  have hp : Tendsto (fun S => pad S U) atTop (𝓝 (fun _ => U)) := by
    apply tendsto_pi_nhds.mpr
    intro x; apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_mem_atTop x] with S hS
    simp [pad,hS]
  obtain ⟨S,hS⟩ := (hp.eventually (H.good.mass_usc (d,0) _ _ hn)).exists
  exact ⟨n,S,sub_lt_iff_lt_add.mpr hS⟩

/-- A single sequence works for every cut; we can ask that every width and
finite test set along it be sufficiently large. -/
lemma Full.cuffs (ok : ℤ → Finset DeckMod → Prop)
    (hok : ∀ᶠ d in atTop, ∀ᶠ S in atTop, ok d S) :
    ∃ (d : ℕ → ℤ) (S : ℕ → Finset DeckMod), (∀ n, ok (d n) (S n)) ∧
      Antitone (fun n => R.cuff (d n) 0 (S n)) ∧
      ∀ U, Tendsto (fun n => (↑(R.cuff (d n) 0 (S n) U) : EReal)) atTop (𝓝 (R.deg U)) := by
  have : Countable DeckMod := red_surjective.countable
  obtain ⟨w,hw,hm,he⟩ := cofinal (fun x : ℕ × Finset DeckMod => R.cuff (2*x.1) 0 x.2)
    (fun x => ok (2*x.1) x.2) (by
    rintro ⟨i,S⟩ ⟨j,T⟩
    obtain ⟨b,hb⟩ := eventually_atTop.mp hok
    let n := i+j+b.toNat
    obtain ⟨S',hS⟩ := H.toLaw.tightens (show i ≤ n by omega) S
    obtain ⟨T',hT⟩ := H.toLaw.tightens (show j ≤ n by omega) T
    obtain ⟨V,hV,hs,ht⟩ := ((hb (2*n) (by omega)).and
      ((eventually_ge_atTop S').and (eventually_ge_atTop T'))).exists
    exact ⟨(n,V),hV,(R.cuff_anti _ _ hs).trans hS,(R.cuff_anti _ _ ht).trans hT⟩)
  refine ⟨_,_,hw,hm,fun U => tendsto_order.2
    ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (H.cuff_lb ..), ?_⟩⟩
  intro r hr
  obtain ⟨b,hb,hbr⟩ := EReal.exists_between_coe_real hr
  obtain ⟨i,S,hS⟩ := H.cuff_lt hb
  obtain ⟨n,hn⟩ := he (i,S)
  filter_upwards [eventually_ge_atTop n] with m hnm
  exact (EReal.coe_lt_coe_iff.mpr ((hm hnm U).trans_lt ((hn U).trans_lt hS))).trans hbr

omit H [Random.API] [UnaryLaws] [TorsionLaws]
include h

lemma Law.cuff_sample {I : Type} [Fintype I] {s : I → P} {d u}
    (hs : ∀ x, x ∈ S ↔ ∃ i, red (s i) = x)
    (hr : (R.tape d u).Reads s)
    {A : C} (p : Spindle.Pack X A I) (U : Sb X) (B : Sb A)
    (hb : ∀ y, y ∈ B ↔ ∀ i, p.proj i y ∈ U) :
    R.cuff d u S U = rk ((R.tape d u).sample p s ⊓ B) - d*rk U := by
  unfold cuff
  let T := R.tape d u
  let V := R.cloud d u (pad S U)
  suffices he : V.sample p s = T.sample p s ⊓ B by
    rw [← he, (hr.smaller cloud_le).rk]
    rfl
  apply le_antisymm
  · refine le_inf (Tape.sample_mono p s cloud_le) ?_
    rintro _ ⟨x,rfl⟩
    refine (hb _).mpr (fun i => ?_)
    rw [Tape.proj_scan]
    simpa [pad,(hs _).mpr ⟨i,rfl⟩] using cloud_mem (V.read_mem x) (s i)

  · have le : T.cut ((T.scan p s).pull B) ≤ V := by
      refine le_cloud.mpr fun f hf => ⟨T.cut_le _ hf, fun t => ?_⟩
      obtain ⟨x,hx,rfl⟩ := Tape.mem_cut.mp hf
      by_cases ht : red t ∈ S
      · simp only [pad, ite_eq_left ht]
        obtain ⟨i,he⟩ := (hs _).mp ht
        exact h.here (T.read_mem x) he (by simpa using (hb _).mp hx i)
      · simp [pad,ht]
    rintro _ ⟨⟨x,rfl⟩,hb⟩
    exact (V.mem_sample ..).mpr ⟨_,le (Tape.read_mem_cut.mpr hb),fun i => (T.proj_scan p s x i).symm⟩



end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
