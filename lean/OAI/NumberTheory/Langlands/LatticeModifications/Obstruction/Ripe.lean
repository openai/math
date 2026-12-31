module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Energy
public import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Nearly full batteries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open Filter

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {d : L → ℝ} {F X Y : Score L} {c k : ℝ}

lemma Regular.best_bound (h : Regular d c) (hk : 0 ≤ k) (hf : F.InRange (-k) k) :
    best d F ≤ (c+k)^2/2 := by
  rw [h.best_eq hf.bounded]
  have dp : (plan d F).nd2 0 ≤ c+k :=
    (h.tilted hk hf).range.nd2_zero_le (add_nonneg h.nonneg hk)
  linarith only [pow_le_pow_left₀ ((plan d F).nd2_nonneg _) dp 2,sq_nonneg (F.nd2 0)]

lemma Up.best_le {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
    {g : M → ℝ} {f : RankHom L M} (h : Up f d g) (hp : 0 < f.scale) (hf : F.Bounded) :
    best d F ≤ best g (f.mapScore F) := by
  have v := (h.reg.choose_spec.bounded_plan hf).l2
  exact (h.earn_le hp v.l1 F).trans
    (h.reg'.choose_spec.earn_le (hf.mapScore f) (v.mapScore f))

end

namespace Block

open CategoryTheory.Langlands
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}
variable [TensorExact C]
variable {F : Score (Sb X.out)}

lemma Fair.wire_le {σ} (h : X.Fair d R) (e : X.Wire Y σ)
    (hd : ∀ i, d i = g (σ i)) (hf : F.Bounded) :
    best (X.price d R) F ≤ best (Y.price g R) (e.out.score F) :=
  (h.raw_wire e hd).best_le (by simp) hf

lemma Fair.best_eq {σ} (h : X.Fair d R) (e : X.Wire Y σ)
    (hd : ∀ i, d i = g (σ i)) (hf : F.Bounded)
    {G} (refeq : e.out.score F = G) :
    best (X.price d R) F = best (Y.price g R) G := by
  subst G
  apply le_antisymm (h.wire_le e hd hf)
  have w : (e.out.score F).Bounded := hf.mapScore e.out.rankHom
  apply ((h.move e hd).wire_le (g := d) e.symm
    (fun i => by rw [hd,Equiv.apply_symm_apply]) w).trans
  exact le_of_eq (congrArg _ (e.out.symm_score_score F))

variable [TensorMeasured D]

/-- Adding another padding factor can only raise the optimal value a little. -/
def Ripe (X : Block W f I) (d : I → M → ℝ) (R : ℝ) (F : Score (Sb X.out)) : Prop :=
  ∀ (Z : Stage f), 0 < len D Z.out →
    best ((X.right Z).price d R) ((post Z.out X.out).mapScore F) ≤
      best (X.price d R) F + 1

private def charge (X : Block W f I) (d : I → M → ℝ) (R : ℝ)
    (F : Score (Sb X.out)) (Z : Stage f) :=
  best ((X.pad Z).price d R) ((pre Z.out X.out).mapScore F)

namespace Fair

private lemma assoc (h : X.Fair d R) (hf : F.Bounded) (Z T : Stage f) :
    charge X d R F (Z.tensor T) =
    charge (X.pad T) d R ((pre T.out X.out).mapScore F) Z :=
  (h.pad _).best_eq (X.assoc h.good Z T) (fun _ => rfl) (hf.mapScore _) (assoc_pre F _ _)

private lemma braid (h : X.Fair d R) (hf : F.Bounded) (Z : Stage f) :
    charge X d R F Z =
    best ((X.right Z).price d R) ((post Z.out X.out).mapScore F) := by
  refine (h.pad Z).best_eq (X.braid Z) (fun _ => rfl) (hf.mapScore _) ?_
  rw [post_eq,RankHom.comp_mapScore]
  rfl

private lemma close (h : X.Fair d R) (hf : F.Bounded) :
    ∀ᶠ c : Cell f in atTop, ∀ t : Cell f,
      charge X d R F t.stage ≤ charge X d R F c.stage + 1 := by
  obtain ⟨k,p,r⟩ := hf.exists_inRange
  refine Cell.close (fun c => (h.pad c.stage).priceReg.best_bound p (r.mapScore _))
    ?_ ?_ zero_lt_one
  · intro Z T e
    refine le_of_eq ((h.pad Z).best_eq ((Wire.refl X).pad h.good e) (fun _ => rfl)
      (hf.mapScore _) ?_)
    exact (pre_nat e.out (.refl _) F).trans (congrArg _ (IsoA.refl_score F))
  · intro Z c
    rw [h.assoc hf]
    exact ((h.pad Z).raw_pre c.stage).best_le c.pos (hf.mapScore _)

theorem ripe (h : X.Fair d R) (hf : F.Bounded) :
    ∀ᶠ c : Cell f in atTop, (X.pad c.stage).Ripe d R ((pre c.stage.out X.out).mapScore F) := by
  filter_upwards [h.close hf] with c hc
  intro Z hp
  rw [← (h.pad _).braid (hf.mapScore _), ← h.assoc hf]
  exact hc (.pair ⟨Z,hp⟩ c)

end Fair
end Block
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
