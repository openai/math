module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Screenings

/-!
# Spectator measures
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Reactor MeasureTheory
namespace Camera
variable (a : Camera U Λ H)

def brim {Λ : Type} (z : LeafBox Λ w) := 1 + ∑ j, ∑ l, (z.2 j l)^2

lemma brim_lower (z : LeafBox Λ w) : 1 ≤ brim z := by unfold brim; simp; positivity

lemma brim_entry (z : LeafBox Λ w) (j l) : |z.2 j l| ≤ brim z := by
  have e := Finset.single_le_sum (f := fun l => (z.2 j l)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  have q := e.trans (Finset.single_le_sum (f := fun j => ∑ l, (z.2 j l)^2)
    (fun _ _ => by positivity) (Finset.mem_univ j))
  rw [abs_le,brim]
  constructor <;> nlinarith [sq_nonneg (z.2 j l+1/2),sq_nonneg (z.2 j l-1/2)]

variable [Fintype Λ] [TopologicalSpace Λ]

lemma brim_compact (b) : IsCompact {z : LeafBox Λ w | brim z ≤ b} := by
  have h := (isCompact_univ (X := w.pos → Λ)).prod
    (isCompact_Icc (a := fun _ : w.pos => fun _ : Fin 3 => -b) (b := fun _ _ => b))
  refine h.of_isClosed_subset (isClosed_le (by unfold brim; fun_prop) continuous_const) ?_
  exact fun z e => ⟨Set.mem_univ _,fun j l => (abs_le.mp ((brim_entry z j l).trans e)).1,
    fun j l => (abs_le.mp ((brim_entry z j l).trans e)).2⟩

variable [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]

variable {a} {c : Col}

lemma settle (x : a.scorecard w c) :
    ∃ ν, Tendsto (fun i => dry (x i)) U.f (𝓝 ν) := by
  apply TailLamp.tight (dry_bound x (fun z => zero_le_one.trans (brim_lower z)) _) brim_lower brim_compact
  exact (Float.const 1).add (Float.sum fun j => Float.sum fun l =>
    (a.pearl_entry w j l).glass.sq)

def audience (x : a.scorecard w c) : FiniteMeasure (LeafBox Λ w) :=
  (settle x).choose

lemma settles (x : a.scorecard w c) :
    Tendsto (fun i => dry (x i)) U.f (𝓝 (audience x)) :=
  (settle x).choose_spec

lemma viewership (x : a.scorecard w c) {f} (h : a.Glass w f) :
    MemLp f 2 (audience x) ∧
      Tendsto (fun i => portion (x i) f) U.f (𝓝 (∫ z, f z ∂(audience x))) := by
  simpa only [dry_portion] using TailLamp.carry_sq (settles x) h.cont
    (dry_bound x (fun _ => sq_nonneg _) h.sq)

variable (a w)

abbrev publicEye := audience (⊤ : a.scorecard w .one)

lemma listens {f} (h : a.Glass w f) :
    a.Value w (fun i k => f (a.label w i k)) (∫ z, f z ∂(a.publicEye w)) := by
  simpa only [Pi.top_apply,portion_top,n_one,Nat.cast_one,one_mul] using!
    (viewership (⊤ : a.scorecard w .one) h).2

lemma heard {f} (h : a.Glass w f) {r}
    (k : a.Value w (fun i j => f (a.label w i j)) r) :
    ∫ z, f z ∂(a.publicEye w) = r :=
  tendsto_nhds_unique (a.listens w h) k

lemma crowded (d : Col) {f} (h : a.Glass w f) :
    Tendsto (fun i => ∑ j, (a.chain w d i).mass j * f (a.placard w d i j))
      U.f (𝓝 (Fintype.card d.pos * ∫ z, f z ∂(a.publicEye w))) :=
  (Tendsto.const_mul _ (a.listens w h)).congr fun _ => (a.across ..).symm

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
