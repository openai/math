module

public import OAI.NumberTheory.ShaAV.MX.Draw
public import OAI.NumberTheory.ShaAV.Metric.Height

/-!
# Basic facts for assembling the transfer results

Compare `ShaFiniteness.Jets.Complete`, e.g. the idle switch proof.
-/

public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness Filter

variable {X : AV} [X.Algebraic] (A : DynData X)

namespace DynData
variable [MetricKit] [X.Standard]

lemma height_tor (t : A.u.Γ) : X.height (A.tor t) = 0 :=
  X.height_of_nsmul_eq_zero A.u.D_pos (A.rat _ (A.tor_mem t)).alg (A.tor_killed t)

/-- Idle switch (all branch points at zero). -/
lemma idle [ArchTorusKit] (M : Type) : ∃ S : SwitchV A.arena M, S.z = 0 := by
  refine ⟨⟨0, fun _ _ => by simp, 0, fun _ _ _ => rfl, ?_, ?_⟩, rfl⟩
  · refine ⟨fun _ _ => A.zero_mem, fun i _ => ?_,
      fun _ _ _ _ _ => .inl (fun _ _ => rfl)⟩
    change X.height 0 ≤ _
    rw [X.height_zero]
    cases i <;> simp only [ParamV.allowance] <;> money only
  · intro s hs
    simp
    money only

omit [MetricKit] [X.Algebraic] [X.Standard] in
lemma level_dyadic (d : ℕ) (hd : d ∣ A.u.D) : ∃ l : ℕ, d = 2^l := by
  rw [A.u.D_dyadic] at hd
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨l, hl⟩

end DynData

variable [NNData] [ArchTorusKit] {A} {l : ℕ} (W : Draw A l)

namespace Draw

lemma good_degree : ∀ᶠ j in atTop, 4^l * W.m ≤ W.m + W.n j := by
  filter_upwards [W.good, (A.tendsto_J l).eventually (eventually_ge_atTop (4^l * W.m))]
    with _ hg hd
  exact hg.degree.symm ▸ hd

variable [NNTheory] [PathKit]

lemma cc_eval (j : ℕ) (z : X) (p : A.Path) (x y : A.Slot l j) :
    PowerSeries.constantCoeff ((W.pack j).eval z p x y) = (W.pack j).center z x y :=
  constantCoeff_pathEval _ _ _ _ _ _ _ _ _ _ _ p.2.1

lemma eval_still (j : ℕ) (z : X) (x y : A.Slot l j) :
    (W.pack j).eval z A.still x y = PowerSeries.C ((W.pack j).center z x y) :=
  pathEval_zero ..

variable [X.Standard]

/-- At full level, a torsion shift is a permutation. -/
lemma perm (hl : 2^l = A.u.D) :
    ∀ᶠ j in atTop, ∀ t x y, (W.pack j).center (A.tor t) x y ≠ 0 →
      y.1.val = x.1.val + (A.arena.iso t).val := by
  filter_upwards [W.identity] with j h t x y
  obtain ⟨g, hg⟩ := A.point_surjective l (A.tor t) (hl.symm ▸ A.tor_killed t)
  let r : A.Slot l j := (x.1 + g, x.2)
  have hr : A.point l r.1 = A.point l x.1 + A.tor t :=
    (map_add ..).trans (congrArg _ hg)
  have eq : (W.pack j).center (A.tor t) x y = (W.pack j).center 0 r y := by
    rw [W.center_eq, W.center_eq, staticEval_apply, staticEval_apply, add_zero, hr]
  rw [eq, h, Matrix.one_apply]
  split
  next h =>
    rw [← h, ← A.torus_point r.1, hr, map_add, A.torus_point, A.torus_tor]
    exact fun _ => rfl
  next => exact fun h => (h rfl).elim

end Draw

end SAV.MX
