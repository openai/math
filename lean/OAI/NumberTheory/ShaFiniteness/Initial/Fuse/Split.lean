module

public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Projection
public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Separate
import OAI.NumberTheory.ShaFiniteness.Op.CRT

/-!
At a separating prime a branch projector can be imitated by
a vertical scalar on arbitrarily long bars. Long-bar detection
therefore gives splitting of the pictures by branch.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle

variable {D : Script} {S : Square D}
variable {s : S.menu} {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

variable (S)

theorem pr_spec (hu : D.Separates u) (s) (σ) :
    (S.still s).Spec (S.still s) ((S.slot s).pr {σ}) u ((S.slot s).hot u (D.proj {σ})) :=
  ⟨(S.slot s).sync (D.rat_proj _) 0 0 u, (S.full s).sends_proj _ hu.unram⟩

theorem lifted_spec (hu : D.Separates u) (s) (hf : f.Good D.n) :
    (S.still s).Spec (S.still s) ((S.slot s).vert f) u ((S.slot s).hot u (D.lift f)) :=
  ⟨(S.slot s).sync (D.rat_lift hf.rat) 0 0 u,
    (S.full s).sends_base_unram (D.rat_lift hf.rat) hu.unram
      ((D.good_lift hf).integralAt _)⟩

theorem imitate (hu : D.Separates u) (l : List S.menu) (σ) (r : ℝ) (hd : 0 ≤ d) :
    ∃ (f : D.R) (hf : f.Good D.n), f.Scalar ∧
      (1-f).DivAt D.n (D.emb u.2 σ) d ∧
      (∀ v : FinEmb D.K u.1, VPlace.mk v ≠ VPlace.mk (D.emb u.2 σ) → f.DivAt D.n v d) ∧
      ∀ s ∈ l, (S.pr_spec hu s σ).bar r = (S.lifted_spec hu s hf).bar r := by
  classical
  have e : ∀ᶠ t in atTop, ∀ s : l.toFinset, r ≤ s.val.val.lo u.1 t :=
    eventually_all.mpr (fun s => S.eventually_lo s.val u.1 r)
  obtain ⟨t, ht, hlo⟩ := ((eventually_ge_atTop d).and e).exists
  obtain ⟨f, hs, hf, -, h1, h2⟩ :=
    Op.crt_one (S := D.S) (G := Gate) (D.emb u.2 σ) D.n (hd.trans ht)
  refine ⟨f, hf, hs, h1.mono ht, fun v hv => (h2 v hv).mono ht, fun s h => ?_⟩
  have k : (D.proj {σ} - D.lift f).DivAt u.2 t := by
    intro τ
    rw [Pi.sub_apply, D.proj_apply, D.lift_apply]
    by_cases h : τ = σ
    · subst τ; rwa [ite_eq_left (Set.mem_singleton σ)]
    · rw [ite_eq_right (show τ ∉ ({σ} : Set D.Br) from h), zero_sub]
      exact (h2 _ (fun he => h (hu.inj he))).neg
  apply Spec.bar_close
  rw [← (S.slot s).hot_sub (h := D.rat_proj _) (k := D.rat_lift hf.rat)]
  intro x hx
  exact Lat.down_anti _ (hlo ⟨s, List.mem_toFinset.mpr h⟩)
    ((S.full s).sends_lo_unram ((D.rat_proj _).sub (D.rat_lift hf.rat)) hu.unram k hx)

theorem split_pic [TapeTheory] (s) {X} (hx : S.tape.Adm X) :
    (S.slot s).Split (S.pic s X) := by
  obtain ⟨u, hu, -⟩ := D.exists_separates 0
  intro σ
  refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  have q : (S.still s).Rational (S.still s) ((S.slot s).pr {σ}) :=
    (S.full s).rational_pr _ 0 0
  refine detect q (S.pr_spec hu s σ) (S.substantial_pic s 0 X) (S.substantial_pic s 0 X) ?_
  intro r _
  obtain ⟨f, hf, hs, -, -, e⟩ := S.imitate hu [s] σ r (le_refl 0)
  rw [e s (by simp), zero_mul]
  exact le_of_eq (gap_eq_zero.mpr ((S.lifted_spec hu s hf).bar_map_le _ (S.scalar_pic s hf hs hx)))

end OAI.NumberTheory.ShaFiniteness.Square
