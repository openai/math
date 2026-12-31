module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Up

/-!
# Energy batteries are directed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

section
open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D] [Abel D] [Measured D]

/-- A positive-size stage serving as extra spectator. -/
structure Cell (f : TFun C D) where
  stage : Stage f
  pos : 0 < len D stage.out

namespace Cell

variable {f : TFun C D} [TensorMeasured D]

@[instance_reducible]
def unit (f : TFun C D) : Cell f :=
  ⟨.unit _, show 0 < len D (tUnit D) by rw [len_tUnit]; exact zero_lt_one⟩

instance : Nonempty (Cell f) := ⟨unit _⟩

@[instance_reducible]
def pair (c d : Cell f) : Cell f :=
  ⟨c.stage.tensor d.stage, (mul_pos c.pos d.pos).trans_eq (len_tObj ..).symm⟩

instance : Preorder (Cell f) where
  le c d := ∃ b : Cell f, Nonempty ((b.stage.tensor c.stage).Link d.stage)
  le_refl c := ⟨unit _, ⟨c.stage.lUnit⟩⟩
  le_trans := by
    rintro c d e ⟨a,⟨i⟩⟩ ⟨b,⟨j⟩⟩
    exact ⟨b.pair a, ⟨(Stage.assoc ..).trans (((Stage.Link.refl _).tensor i).trans j)⟩⟩

instance : IsDirectedOrder (Cell f) :=
  ⟨fun c d => ⟨c.pair d, ⟨d,⟨Stage.braid ..⟩⟩,⟨c,⟨Stage.Link.refl _⟩⟩⟩⟩


/-- Eventually all padded versions of the same cost are near the supremum.
`v X` is the cost spent when padding by X; for us an energy. -/
lemma close {v : Stage f → ℝ} {b : ℝ}
    (bound : ∀ c : Cell f, v c.stage ≤ b)
    (equiv : ∀ {X Y : Stage f}, X.Link Y → v X ≤ v Y)
    (up : ∀ X (c : Cell f), v X ≤ v (c.stage.tensor X))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : Cell f in Filter.atTop, ∀ d : Cell f, v d.stage ≤ v c.stage + ε := by
  let w : Cell f → ℝ := fun c => v c.stage
  obtain ⟨c,hc⟩ : ∃ c, (⨆ d, w d) - ε < w c :=
    exists_lt_of_lt_ciSup (sub_lt_self _ hε)
  refine Filter.eventually_atTop.mpr ⟨c, ?_⟩
  rintro c' ⟨a,⟨i⟩⟩ d
  have x : w d ≤ ⨆ c, w c := le_ciSup ⟨b, Set.forall_mem_range.mpr bound⟩ _
  have y : w c ≤ w c' := (up _ a).trans (equiv i)
  exact x.trans ((sub_lt_iff_lt_add.mp (hc.trans_le y)).le)

end Cell

end

section
variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Centered variance bound at a single battery. -/
structure Calm (d : L → ℝ) (μ V : ℝ) : Prop where
  mean : d ⊤ = μ * rk (⊤ : L)
  bound (F : Score L) : F.L2 → earn (center d μ) 0 F ≤ V / 2

variable [CutOK L] {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
    {d : L → ℝ} {g : M → ℝ} {f : RankHom L M} {μ V : ℝ}

lemma Up.calm (h : Up f d g) (hp : 0 < f.scale) (k : Calm g μ V) : Calm d μ V where
  mean := by
    apply mul_left_cancel₀ hp.ne'
    rw [h.top,k.mean,f.rk_top_scale]
    ring
  bound F hF := by
    apply ((h.center μ).earn_le hp hF.l1 0).trans
    rw [RankHom.mapScore_zero]
    exact k.bound _ (hF.mapScore f)

end

namespace Block

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}
variable {μ V : ℝ}

lemma Fair.calm {σ} (h : X.Fair d R) (e : X.Wire Y σ) (hd : ∀ i, d i = g (σ i))
    (k : Calm (Y.fees g R) μ V) : Calm (X.fees d R) μ V :=
  (h.fee_wire e hd).calm (by simp) k

/-- Uniform variance bound, with arbitrary padding. -/
structure Steady (X : Block W f I) (d : I → M → ℝ) (R μ V : ℝ) : Prop
    extends X.Fair d R where
  nn : 0 ≤ V
  padded (Z : Stage f) : Calm ((X.pad Z).fees d R) μ V

namespace Steady

lemma calm (h : X.Steady d R μ V) : Calm (X.fees d R) μ V :=
  h.toFair.calm (X.unit h.good).symm (fun _ => rfl) (h.padded _)

lemma pad (h : X.Steady d R μ V) (Z : Stage f) : (X.pad Z).Steady d R μ V :=
  ⟨h.toFair.pad Z,h.nn,fun T =>
    ((h.toFair.pad Z).pad T).calm (X.assoc h.good T Z).symm (fun _ => rfl) (h.padded _)⟩

lemma move {σ} (h : X.Steady d R μ V) (e : X.Wire Y σ) (hd : ∀ i, d i = g (σ i)) :
    Y.Steady g R μ V :=
  ⟨h.toFair.move e hd,h.nn,fun Z =>
    ((h.toFair.move e hd).pad Z).calm
      (e.pad h.good (Stage.Link.refl Z)).symm
      (fun i => by rw [hd, Equiv.apply_symm_apply]) (h.padded Z)⟩


lemma right (h : X.Steady d R μ V) (Z : Stage f) : (X.right Z).Steady d R μ V :=
  (h.pad Z).move (X.braid Z) (fun _ => rfl)

lemma tensor_of_calm
    {ν U : ℝ} (h : X.Steady d R μ V) (h' : Y.Steady g R ν U)
    (k : ∀ X' : Block W f I, X'.Steady d R μ V →
      Calm ((X'.tensor Y).fees (Sum.elim d g) R) (μ+ν) (V+U)) :
    (X.tensor Y).Steady (Sum.elim d g) R (μ+ν) (V+U) :=
  ⟨h.toFair.tensor h'.toFair, add_nonneg h.nn h'.nn, fun Z =>
    ((h.toFair.tensor h'.toFair).pad Z).calm (X.tensorPad Y h.good Z).symm
      (fun _ => rfl) (k _ (h.pad Z))⟩

end Steady
end Block

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
