module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Road.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Quad

/-!
# Slot certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {N : Ac.{0}} [Tensor N]

/-- One local output budget. -/
structure Sized (p : Budget) (a x : ℝ) : Prop where
  close : |a-x| ≤ p.e
  left : |a| ≤ p.M
  right : |x| ≤ p.M

/-- Conditions throughout one studio. -/
structure Sonde (T : Tray) (F : Face) (R : ℝ) (b : Book N Token) (c : Cost N) (r : RateCard)
    (σ : ℕ → (Col → ℝ) → ℝ) (p : Budget) : Prop where
  studio : Studio b c T.kit.tokens
  size {s t X A} : Balloon T F s t R X → Stow T s t X A →
    Sized p (c.rank (b.v (X ∪ A)) / r.rate t.pay) (σ s (Tokens.widthR X))
  blank {s t X A B} : Balloon T F s t R X → Stow T s t X A → Stow T s t X B →
    Disjoint A B → High c (b.mul (X ∪ A) B (X ∪ A ∪ B)) (p.e * r.rate t.pay)
  plain {s t X Y} : Balloon T F s t R X → Balloon T F s t R (X ∪ Y) →
    Disjoint X Y → High c (b.mul X Y (X ∪ Y)) (p.e * r.rate t.pay)

namespace Road

-- shadow N via name C
variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Tensor (C i)]
variable {P : Settings} {T : Tray} {F : Face}
    (d : Road U C P T F) {X Y : Tokens} {s : ℕ} {t : Token} {A B : Badges}

lemma sonde_rank (a : Balloon T F s t P.R X) :
    Tendsto (fun i => d.weight X i / (d.r i).rate t.pay) U.f (𝓝 (d.σ s (width X.pay))) := by
  refine (d.unary a.hit).congr' ?_
  filter_upwards [d.stock] with i h
  unfold weight rank b
  rw [h.workshop.toMeter.rank_iso (h.bareIso d.names a.valid a.plain),a.base]
  rfl

lemma emit_high {x : Badge} (a : Hit T F s x A) {B' : Badges}
    (j : CatWords A B B') (b : Hit T F s x B') {u : ℝ} (hu : 0 < u) :
    ∀ᶠ i in U.f, High (d.c i) ((d.w i).b.mul A B B') (u * (d.r i).rate x) := by
  rw [←j.eq]
  by_cases e : B = ∅
  · subst B; rw [union_empty]
    filter_upwards [d.stock] with i h
    exact (High.empty h.workshop.toMeter h.valid.book a.sub).mono
      (mul_nonneg hu.le (RateCard.pos ..).le)
  have n := nonempty_iff_ne_empty.mpr e
  have below : Below T x B :=
    ⟨j.right.trans b.sub, fun y m => by
      have d : y.slot ∈ B'.slots := mem_image_of_mem _ (j.right m)
      rw [b.slots,mem_singleton] at d
      exact d.trans b.slot.symm,
     fun y m => b.fast y (j.right m) (fun w => disjoint_left.mp j.disj a.mem (w ▸ m))⟩
  have l : (T.shelf F).Unary s B := by
    refine ⟨below.valid,a.active,?_⟩
    obtain ⟨y,m⟩ := n
    refine Subset.antisymm (image_subset_iff.mpr fun _ m =>
      mem_singleton.mpr ((below.slot _ m).trans a.slot))
      (singleton_subset_iff.mpr (mem_image.mpr ⟨y,m,(below.slot _ m).trans a.slot⟩))

  filter_upwards [d.stock,d.sorted,
    d.oracle.core.emit a.toUnary l (a.lags below) j.disj _ hu] with i h o g
  rw [zero_add,a.unit o, div_le_iff₀ (RateCard.pos ..)] at g
  exact ⟨⟨_,(d.w i).turn _ _ _⟩,
    h.light {B} (singleton_subset_iff.mpr (mem_powerset.mpr below.valid)),g⟩

lemma plain_high (a : Balloon T F s t P.R X) (b : Balloon T F s t P.R (X ∪ Y))
    (k : Disjoint X Y) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ i in U.f, High (d.c i) ((d.b i).mul X Y (X ∪ Y)) (u * (d.r i).rate t.pay) := by
  have j : CatWords X Y _ := ⟨k,rfl⟩
  filter_upwards [d.stock,d.emit_high (s:=s) (x:=t.pay) (by rw [a.base]; exact a.hit)
    (d.names.takes_base.cat j b.valid) (by rw [b.base]; exact b.hit) hu] with i h k
  exact (h.wrap d.names j b.valid b.plain).high h.workshop.toMeter k


variable [Couple] [ColKit]

lemma sized (a : Balloon T F s t P.R X) {B : Tokens} (b : Stow T s t X B)
    (p : Budget) {v : ℝ}
    (l : (3*T.card + 1)*P.δ ≤ p.e/3)
    (q : |d.σ s (width X.pay) - v| ≤ p.e/3) (h : |v| ≤ p.M-p.e) :
    ∀ᶠ i in U.f, Sized p (d.weight (X ∪ B) i / (d.r i).rate t.pay) v := by
  have up : 0 < p.e/3 := by have := p.positive; positivity
  filter_upwards [d.blank_close a b,
    (d.sonde_rank a).eventually (Metric.ball_mem_nhds _ up)] with i g k
  rw [Real.dist_eq] at k
  rw [←div_le_iff₀ (RateCard.pos ..),← abs_of_pos ((d.r i).pos t.pay),←abs_div,sub_div] at g
  have w : |d.weight (X ∪ B) i / (d.r i).rate t.pay - v| ≤ p.e := by
    rw [abs_le] at q g ⊢
    rw [abs_lt] at k
    constructor <;> linarith only [q,g,l,k]
  refine ⟨w, ?_, by linarith⟩
  rw [abs_le] at w h ⊢
  constructor <;> linarith only [w,h]

lemma sonde (σ : ℕ → (Col → ℝ) → ℝ) (p : Budget)
    (l : (3*T.card + 1)*P.δ ≤ p.e/3)
    (k : ∀ {s t X}, Balloon T F s t P.R X →
      |d.σ s (width X.pay) - σ s (Tokens.widthR X)| ≤ p.e/3 ∧ |σ s (Tokens.widthR X)| ≤ p.M-p.e) :
    ∀ᶠ i in U.f, Sonde T F P.R (d.b i) (d.c i) (d.r i) σ p := by
  have z : ∀ᶠ i in U.f, ∀ s ∈ F.slots, ∀ t ∈ T.kit.tokens,
      ∀ X ∈ T.kit.tokens.powerset, Balloon T F s t P.R X →
      (∀ A ∈ T.kit.tokens.powerset, Stow T s t X A →
        Sized p (d.weight (X ∪ A) i / (d.r i).rate t.pay) (σ s (Tokens.widthR X)) ∧
        ∀ B ∈ T.kit.tokens.powerset, Stow T s t X B → Disjoint A B →
          High (d.c i) ((d.b i).mul (X ∪ A) B (X ∪ A ∪ B)) (p.e * (d.r i).rate t.pay)) ∧
      ∀ Y ∈ T.kit.tokens.powerset, Balloon T F s t P.R (X ∪ Y) → Disjoint X Y →
        High (d.c i) ((d.b i).mul X Y (X ∪ Y)) (p.e * (d.r i).rate t.pay) := by
    simp only [eventually_all_finset,eventually_imp_distrib_left,eventually_and]
    intro s _ t _ X _ a
    refine ⟨?_,fun _ _ b j => d.plain_high a b j p.positive⟩
    intros A _ b
    refine ⟨d.sized a b p l (k a).1 (k a).2, ?_⟩

    intro B _ c j
    exact (d.blank_high a b c j).mono fun i g => g.mono
      (mul_le_mul_of_nonneg_right (by linarith [p.positive]) (RateCard.pos ..).le)
  have mem {s t X} (a : Balloon T F s t P.R X) : t ∈ T.kit.tokens := by
    obtain ⟨y,m,e⟩ := mem_image.mp a.hit.mem
    exact Token.pay_injective e ▸ a.valid m
  filter_upwards [z,d.stock] with i g h
  refine ⟨⟨h.validBook d.names,h.workshop.toMeter,Tray.slotSplit d.names h.signed_sep⟩,?_,?_,?_⟩
  · exact fun a b =>
      ((g _ a.active _ (mem a) _ (mem_powerset.mpr a.valid) a).1
        _ (mem_powerset.mpr b.valid) b).1
  · exact fun a b c =>
      ((g _ a.active _ (mem a) _ (mem_powerset.mpr a.valid) a).1
        _ (mem_powerset.mpr b.valid) b).2 _ (mem_powerset.mpr c.valid) c
  · exact fun a b =>
      (g _ a.active _ (mem a) _ (mem_powerset.mpr a.valid) a).2
        _ (mem_powerset.mpr (subset_union_right.trans b.valid)) b

end Road


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
