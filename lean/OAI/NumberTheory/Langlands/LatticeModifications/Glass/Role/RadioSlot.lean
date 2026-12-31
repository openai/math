module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.StationMint

/-!
# One-slot radio
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Crystal

variable [U.CI] [HasStucco.{u} S] (pier : Pier.{u} f l) {k : ℕ}
  {N : Stand r.v {k}} {X : Role U r} (stall : X.Stall N)
omit [U.CI] [HasStucco.{u} S] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] in
lemma sold_le {b : Audio f C P v} {s T h} {p q : (X.aerial b).Pic v} (sold : X.Sold b s T h p)
    (supplied : X.Supplied b s T h q) :
    p ≤ q :=
  sold.le supplied

include pier stall

private lemma reach_air (P : Reserve) (v : Viewport U)
    {z} (hz : z ∈ N.cone)
    {H g h} (hp : 0 < h) (gp : 0 < g) (hh : h < H) :
    ∃ p : Capsule.Plugs X.sites, p.Countable ∧ ∀ q : Channel f P v, ∃ x,
      (X.play q.b 0).Chimes v (X.jobs v N z) H p x ∧
      gap (X.board q.b N 0 z H) x ≤ rk (X.board q.b N 0 z H)
        - Real.exp (-g) * rk (X.board q.b N 0 z h) := by
  obtain ⟨m, mp, low⟩ := foot (N.goodCone.pos hz)
  obtain ⟨a, w⟩ := Tempo.obtain_tempo stall.visit.staff X.valid
  let s : Tint := 0 + Pi.single a g
  have le : 0 ≤ s := by intro i; by_cases e : i = a <;> simp [s, e, gp.le]
  obtain ⟨p, c, hs⟩ := probe pier stall w P v hz (fun i => (low i).le) mp gp
    (show s = 0 + Pi.single a g from rfl) hp hh (lt_add_one _)
  refine ⟨_, c, fun q => ?_⟩
  obtain ⟨x, e, -, ch⟩ := hs q
  let mint := assured_mint pier stall (ready_band pier q.b stall)
  have z' := N.goodCone.toWing hz
  refine ⟨x, ch, (gap_anti_right (sold_le (mint.rich.sold z' s h) e) _).trans ?_⟩
  rw [gap, inf_eq_right.mpr ((mint.mono le z' h).trans
    ((mint.outline 0).mono z' hh.le)), mint.scale s z' h, factor_step w.mem,
    show X.factor 0 = 1 by simp [factor], one_mul]

lemma airwaves (P : Reserve) (v : Viewport U) :
    X.Anthems f P v N where
  ready q := ready_band pier q.b stall
  ring z hz h hp := by
    obtain ⟨g, -, hg, lg⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have den (i) : 1 < 1 + g i := lt_add_of_pos_right _ (hg i)
    choose p c ha using (fun i => reach_air pier stall P v hz
      (div_pos hp (zero_lt_one.trans (den i))) (hg i) (div_lt_self hp (den i)))
    refine ⟨_, Set.countable_iUnion c, fun q => ?_⟩
    choose x ch b using fun i => ha i q
    refine Capsule.Chimes.union ch (fun ε he => ?_)
    let u := X.board q.b N 0 z
    have cont : Continuous (fun h => rk (u h)) := by
      have g := ((ready_band pier q.b stall).outline 0).continuous_gap
        (N.goodCone.toWing hz) ⊥
      simpa [gap] using g
    have near : Tendsto (fun i => h / (1+g i)) atTop (𝓝 h) := by
      simpa using! (tendsto_const_nhds (x := h)).div (lg.const_add 1) (by simp)
    have l : Tendsto (fun i => rk (u h) - Real.exp (-(g i)) * rk (u (h / (1+g i))))
        atTop (𝓝 0) := by
      simpa using (((Real.continuous_exp.tendsto _).comp lg.neg).mul ((cont.tendsto _).comp
        near)).const_sub (rk (u h))
    obtain ⟨i, e⟩ := (l.eventually (gt_mem_nhds he)).exists
    exact ⟨i, (b i).trans_lt e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
