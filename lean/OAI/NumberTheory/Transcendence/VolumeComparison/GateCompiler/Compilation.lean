module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Recipe
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.DilutionBounds
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Stencil
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Fast
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.MidpointCost
import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.SimultaneousSorting

/-!
# Final compilation

Approximate after choosing the uniform slots count.
Bake by clip+mesh recursion; pad at the end.

Adaptation from the original lattice compilation step in `HasSeedFactorization`.
Same credits; also credits as in `ServeProof`, `Stencil`, `Fast`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice PeriodBounds Stencil EvaluationScale

variable {ι : Type}

universe v

private theorem stretch {α : Type*} {o : α} {r : ℝ}
    {p : Sheet ι α} (g : p.Sealed (o, 0) r) {M : ℕ} (h : p.size ≤ M) :
    ∃ q : Sheet ι α, Padded o r p q ∧ q.Sealed (o, 0) r ∧ q.size = M ∧
      (∀ P, p.All P → q.All P) ∧
      (∀ {W : Type v} [Lattice W] [Book W] U (f : α → W), q.play U f = p.play U f) := by
  induction M, h using Nat.le_induction with
  | base => exact ⟨p, .refl, g, rfl, fun _ k => k, fun _ _ => rfl⟩
  | succ M _ ih =>
    obtain ⟨_, s, ⟨h, q, rfl⟩, b, c, e⟩ := ih
    let q' := q.inf (.leaf (o, 0) r)
    refine ⟨_, .step q s, ⟨h, q', rfl⟩, by rw [← b]; rfl, fun P k =>
      ⟨⟨(c P k).1, (c P k).1.2⟩, (c P k).2⟩, fun U f => ?_⟩
    rw [← e]
    simp only [Pairing.Term.guard, Sheet.play_sup, Sheet.play_inf, inf_assoc, inf_idem]

variable {G : Reg ι → Type} {X Z : Reg ι} {d : EvaluationScale ι} {n D M w : ℕ} {ε : ℝ}

def tollRate (n D : ℕ) : ℕ := tariff n D + tariff D D + tariff D D

lemma compile {r : MeshScale (ε/2) w}
    (h : Guarantees.{1,1} D (tollRate n D) (ε/2) M w r)
    {x : Seed G X} {b : Cable (X.prod Z)}
    (div : DivPow Z X)
    (hb : d.Stage D b)
    {t : Rope ι (Script G (X.prod Z))}
    (depth : t.depth ≤ D)
    (pays : t.All fun a => a.depth ≤ D ∧ a.gates ⊆ x.gates)
    (err : ∀ [OperatorBounds] (C : PriceSystem ι), d.Trial C → ∀ τ,
      dist (t.read C.U (endpoint C τ b)) (x.eval C τ ⊠ hallO C _) ≤ ε/2*d.R) :
    ∃ p, MeshPlanBounds d n r x b t p ∧ d.Receipt n (D+M) w ε x b p := by
  obtain ⟨sz, mk, g, a, c⟩ := h.compiles d.hR (.ident _) t depth
  obtain ⟨p, pad, g', sz', a', e⟩ := stretch.{1} g (sz.trans (Nat.le_add_left M D))
  have plan : MeshPlanBounds d n r x b t p := by
    refine ⟨pad, fun _ _ => e _ _, ?_⟩
    intro _ C T τ E
    have f : t.All fun a => d.Fast (tollRate n D) (endpoint C τ b a) (b.eval C) :=
      pays.imp fun a ha =>
        let g := hb.fast T
        (g.play ha.1 (Script.all_iff.mpr fun _ j => Seed.all_iff.mp E _ (ha.2 j))).symm.trans g
    rw [planEval, e]
    exact ⟨f.imp (fun _ z => h.clip d.hR z.rapid),
      c _ _ (f.imp fun _ z => by rw [endpoint, Script.play_ident]; exact z.rapid)⟩
  refine ⟨p, plan, div, hb.mono (Nat.le_add_right ..), ⟨sz'.le,
    a' _ (a (fun s => s.depth ≤ D+M) (by simp)
      (pays.imp (fun _ k => k.1.trans (Nat.le_add_right ..)))),
    a' _ (mk.mono (d.pay_mono (Nat.le_add_left ..)))⟩,
    a' _ (a (fun s => s.gates ⊆ _) (by simp) (pays.imp (fun _ k => k.2))),
    g', sz', ?_⟩
  intro _ C T τ E
  exact (dist_triangle ..).trans
    ((add_le_add (plan.cost C T τ E).2 (err C T τ)).trans (le_of_eq (by ring)))

theorem cook {b : Budget} (good : Service n b) (he : 0 < ε) :
    Nonempty (MeshCompiler n b ε) := by
  -- also cf. the more general arithmetic choice in Current.ResidueProof
  obtain ⟨m, hm⟩ := exists_nat_ge ((b.lay / (ε/2))^2)
  have l : b.lay / √(m+1:ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (half_pos he)]
    exact Real.le_sqrt_of_sq_le (hm.trans (by simp))
  let D := b.serve m
  obtain ⟨M, w, r, g⟩ := available.{1,1} D (Nat.cast_nonneg (tollRate n D)) (half_pos he)
  have make {ι : Type} {G : Reg ι → Type} {X : Reg ι}
      (d : EvaluationScale ι) (x : Bool → Seed G X) (h : ∀ i, d.InputBounds n (x i)) :
      ∃ (Z : Reg ι) (base : Cable (X.prod Z)) (plans : Bool → Plan G (X.prod Z)),
        Result d n m r x (recipe d n x) base plans ∧
        ∀ i, d.Receipt n (D+M) w ε (x i) base (plans i) := by
    have s := good.good d x h
    let p := recipe d n x
    let base := p.pan.baseline m
    have each (i : Bool) : ∃ q, MeshPlanBounds d n r (x i) base (orders p.pan m (p.menu i)) q ∧
        d.Receipt n (D+M) w ε (x i) base q := by
      have t := s.ordered i
      refine compile g (good.div d x h m) (s.stage m) (t.depth m) (t.pays m) ?_
      intro _ C T τ
      refine (t.error C T τ m).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right l d.hR.le
    choose q clippedMesh ok using each
    exact ⟨_, base, q, .of_meshPlan _ clippedMesh, ok⟩
  let a : PaddedCompiler n ε := {
    M := D+M
    w := w
    w_pos := g.pos
    w_le := g.le.trans (Nat.le_add_left ..)
    make := fun d x h =>
      let ⟨_, _, p, _, ok⟩ := make d x h
      ⟨_, _, fun i => ⟨p i, ok i⟩⟩
    test := fun d x => Result d n m r x (recipe d n x)
    ride := make }
  exact ⟨⟨m, l, a, r, fun _ _ _ _ _ e => e⟩⟩

public theorem feast [OperatorBounds] : SeedCompilation where
  available n :=
    let ⟨_, g⟩ := service n
    ⟨_, g, fun _ => cook g⟩
  caddy := SortedPadding.claim_proof
  flexible := flexible
  bare d n a h g _ := bare d n a h g
  all_layoutEndpoints := all_layoutEndpoints
  midpoint_rules _ := pieces
  mesh_rules U z o _ n _ hw hd := {
    clip_leaf := fun _ => by
      have q : Filter.limUnder U.toFilter 0 = (0:ℝ) := tendsto_const_nhds.limUnder_eq
      rw [clippedMesh, Sheet.play_guard, Sheet.play_leaf, q, add_zero, shift_zero]
    clip_seg := fun _ x y => by
      rw [clippedMesh, Sheet.play_guard, play_meshStep U z (marks_clippedMesh o n hw hd x) (marks_clippedMesh o n hw hd y)] }

public theorem SeedCompilation.of_prerequisites [OperatorBounds] : SeedCompilation :=
  feast

end OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula
