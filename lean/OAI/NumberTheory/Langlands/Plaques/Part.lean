module

public import OAI.NumberTheory.Langlands.Plaques.Step
public import OAI.NumberTheory.Langlands.Plaques.Shadow

public import Mathlib.Order.Filter.Germ.Basic

/-!
# Finite receipt calculus

A price on independent coins, eventually obeying each required
additivity law, integrates on step weights as a linear map to price germs.
Usual normalization for any fine enough plaque.

Any uniform bound condition eventually valid for each coin implies,
up to a geometric factor and on each finite list of weights, the
usual bound eventually—even a common bounded CLM extension there.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Plaques

open Topology.Langlands

open Set Filter _root_.Topology MeasureTheory

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    {P : Plaques J D} {U : Subgroup J} {O : Set J}


/-- Check on fine coins. -/
def Stretch (P : Plaques J D) (U : Subgroup J) (O : Set J) :=
  ∀ q : P.simple → Prop, q 0 →
    (∀ x y, q x → q y → q (x+y)) → (∀ (c : ℂ) x, q x → q (c • x)) →
    (∀ V, IsCO V → V ≤ U → ∀ b (h : P.Coin V O b), q (P.bit h.small)) →
    ∀ x, q x

variable {I : Type*} {l : Filter I}

/-- Operator norm control on any finite request.
`G` allows guards: at a given index if any of these budgets apply,
the bound applies with each of them. -/
def Buffer (G : I → ℝ → Prop) (K : ℝ) (L : P.simple →ₗ[ℂ] Germ l ℂ) : Prop :=
  ∀ s : Set (P.simple × (I → ℂ)), s.Finite →
    (∀ a ∈ s, L a.1 = a.2) →
    ∀ᶠ i in l, ∃ f : P.weights →L[ℂ] ℂ, (∀ C, G i C → ‖f‖ ≤ K*C) ∧
      ∀ a ∈ s, f (P.launch a.1) = a.2 i

lemma Buffer.bound {G K} {L : P.simple →ₗ[ℂ] Germ l ℂ} (h : Buffer G K L)
    {z} (c : I → ℂ) (e : L z = c) :
    ∀ᶠ i in l, ∀ C, G i C → ‖c i‖ ≤ K*C*‖z‖ := by
  filter_upwards [h _ (finite_singleton (z,c)) (by simpa)] with i hi
  obtain ⟨f,n,r⟩ := hi
  have m : f (P.launch z) = c i := r _ (mem_singleton _)
  intro C g
  rw [← m]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right (n _ g) (norm_nonneg _))

variable [MeasurableSpace J] (U O) (vol : Measure J)

def PartReceipt (t : I → Set D → ℂ) (L : P.simple →ₗ[ℂ] Germ l ℂ) : Prop :=
  ∀ V, IsCO V → V ≤ U → ∀ b (h : P.Coin V O b),
    L (P.bit h.small) = (↑(vol.real V) : ℂ) • ((fun i => t i (flood U b)) : Germ l ℂ)

variable (P)

private def Answers (t : Set D → ℂ) (s : Set (Set D)) (f : P.weights →L[ℂ] ℂ) :=
  ∀ V, IsCO V → V ≤ U → ∀ b (h : P.Coin V O b), flood U b ∈ s →
    f (P.launch (P.bit h.small)) = vol.real V * t (flood U b)

private def Reserved (s : Set (Set D)) :=
  s.Finite ∧ ∀ a ∈ s, P.Coin U O a

private def Captured (l : Filter I) (t : I → Set D → ℂ)
    (w : I → (P.weights →L[ℂ] ℂ) → Prop) :=
  ∃ s, Reserved P U O s ∧ ∀ᶠ i in l, ∀ f, Answers P U O vol (t i) s f → w i f

variable {P U O vol} {t : I → Set D → ℂ}

variable (P U O vol l t)

private def captures : Filter (I × (P.weights →L[ℂ] ℂ)) where
  sets := {x | Captured P U O vol l t (fun i f => (i,f) ∈ x)}
  univ_sets :=
    ⟨∅,⟨finite_empty,nofun⟩, Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s,r,h⟩ e
    exact ⟨s,r,h.mono fun _ hi _ a => e (hi _ a)⟩
  inter_sets := by
    rintro _ _ ⟨s,r,h⟩ ⟨s',r',h'⟩
    exact ⟨s ∪ s',⟨r.1.union r'.1,fun _ m => m.elim (r.2 _) (r'.2 _)⟩,
      (h.and h').mono fun _ hi f a =>
        ⟨hi.1 f (fun _ g k _ c m => a _ g k _ c (.inl m)),
         hi.2 f (fun _ g k _ c m => a _ g k _ c (.inr m))⟩⟩

private lemma pulls {w : I → Prop} (h : ∀ᶠ i in l, w i) :
    ∀ᶠ p in captures P U O l vol t, w p.1 :=
  ⟨∅,⟨finite_empty,nofun⟩, h.mono fun _ i _ _ => i⟩

variable {P U O} [IsTopologicalGroup J]

private def Matches (z : P.simple) (x : I → ℂ) (U : Subgroup J) (O : Set J) :=
  ∀ᶠ p in captures P U O l vol t, p.2 (P.launch z) = x p.1

private lemma match_bit (co : IsCO U) (pat : Patrol U O) {V} (c : IsCO V)
    (le : V ≤ U) {b} (h : P.Coin V O b) :
    Matches l vol t (P.bit h.small) (fun i => vol.real V * t i (flood U b)) U O :=
  ⟨{_},⟨finite_singleton (flood U b),by simpa using h.pay pat co le⟩,
    Eventually.of_forall fun _ _ a => a _ c le _ h (mem_singleton _)⟩

private lemma match_all (co : IsCO U) (pat : Patrol U O) (stretch : P.Stretch U O)
    (z : P.simple) :
    ∃ x, Matches l vol t z x U O := by
  unfold Matches
  exact stretch (fun z => ∃ x : I → ℂ, ∀ᶠ p in captures P U O l vol t, p.2 (P.launch z) = x p.1)
    ⟨fun _ => 0, Eventually.of_forall fun _ => by simp⟩
    (fun _ _ ⟨x,m⟩ ⟨y,n⟩ => ⟨x+y, (m.and n).mono fun _ h => by
      rw [map_add,map_add,h.1,h.2,Pi.add_apply]⟩)
    (fun c _ ⟨x,m⟩ => ⟨c • x,m.mono fun _ h => by
      rw [map_smul,map_smul,h,Pi.smul_apply]⟩)
    (fun V c le b h => ⟨fun i => vol.real V * t i (flood U b),match_bit l vol t co pat c le h⟩) z

variable {t} [T2Space J] [BorelSpace J] [vol.IsHaarMeasure] [vol.IsMulRightInvariant]

private lemma reflects (co : IsCO U) (pat : Patrol U O) (col : P.Colorable U (O \ U)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃t G⦄, P.PartAdd U O l t → P.PartBound U O l G t →
      ∀ w : I × (P.weights →L[ℂ] ℂ) → Prop,
        (∀ᶠ p in captures P U O l vol t, w p) →
        ∀ᶠ i in l, ∃ f, (∀ C, G i C → ‖f‖ ≤ K*C) ∧ w (i,f) := by
  obtain ⟨M,m,h⟩ := coin_extension vol co pat col
  obtain ⟨N,n,g⟩ := temporary col l
  refine ⟨_, mul_nonneg m n, ?_⟩
  rintro t G add bd w ⟨s,r,k⟩
  filter_upwards [k, g add bd s r.1 r.2] with i hi gi
  obtain ⟨f,hf,rng,e,b⟩ := gi
  obtain ⟨_,⟨a,rfl⟩,mx⟩ := exists_max_image _ norm rng (range_nonempty f)
  obtain ⟨f',norm,-,a'⟩ := h _ hf ‖f a‖ fun x _ => mx _ (mem_range_self x)
  refine ⟨f',fun C c => norm.trans ?_,hi f' ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b C c a) m
  · intro V co le d hc hd
    rw [← e _ hd]
    exact a' _ co le _ hc

/-- Finite-request receipt theorem. -/
theorem part_receipt (co : IsCO U) (pat : Patrol U O)
    (col : P.Colorable U (O \ U)) (stretch : P.Stretch U O) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, P.PartAdd U O l t →
      ∃ L : P.simple →ₗ[ℂ] Germ l ℂ, PartReceipt U O vol t L ∧
        ∀ G, P.PartBound U O l G t → Buffer G K L := by
  obtain ⟨K,hK,r⟩ := reflects l vol co pat col
  refine ⟨K,hK,?_⟩
  intro t add
  choose x mx using match_all l vol t co pat stretch
  unfold Matches at mx
  have un (z) (y : I → ℂ)
      (m : ∀ᶠ p in captures P U O l vol t, p.2 (P.launch z) = y p.1) :
      (x z : Germ l ℂ) = y := by
    have b : P.PartBound U O l (fun _ _ => False) t :=
      fun _ _ => Eventually.of_forall fun _ _ => False.elim
    apply Germ.coe_eq.mpr
    filter_upwards [r add b _ ((mx z).and m)] with i hi
    obtain ⟨_,-,e,g⟩ := hi
    exact e.symm.trans g
  let L : P.simple →ₗ[ℂ] Germ l ℂ :=
    { toFun := fun z => x z
      map_add' := fun a b => un (a+b) (x a + x b) <|
        ((mx a).and (mx b)).mono fun _ h => by
          rw [map_add,map_add,h.1,h.2,Pi.add_apply]
      map_smul' := fun c a => un (c • a) (c • x a) <|
        (mx a).mono fun _ h => by rw [map_smul,map_smul,h,Pi.smul_apply] }
  refine ⟨L,fun _ c le _ h => un _ _ (match_bit l vol t co pat c le h), ?_⟩
  intro G bd s hs eq
  exact r add bd (fun p => ∀ a ∈ s, p.2 (P.launch a.1) = a.2 p.1)
    ((eventually_all_finite hs).mpr fun a ha => by
      have e := Germ.coe_eq.mp (show (x a.1 : Germ l ℂ) = a.2 from eq a ha)
      filter_upwards [mx a.1, pulls P U O l vol t e] with p m i
      exact m.trans i)

end OAI.NumberTheory.Langlands.Plaques
