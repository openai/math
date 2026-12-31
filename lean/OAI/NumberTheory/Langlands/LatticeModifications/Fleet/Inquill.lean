module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Icing

/-!
# Multi-patch seed law
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open CategoryTheory.Langlands
open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  (f : Fleet R p)

/-- Multi-patch law: as Brisk, with a second worker pair.
For a single patch, pairs may coincide. Capacity may depend on
a bound on the number of patches. -/
def InquillOn (l : S.Scope p) (y : S.QuakeShape) (n : ℕ) (B : ℝ)
    (hood : ℕ → Set (Offset S.n F)) : Prop :=
  ∀ (s : Bool) (x : Chip) (k k' N : ℕ)
    {T : Set S.clock.Color}, IsCompact T → (∀ t ∈ T, Ordered p y s t ∧ ‖t‖ ≤ B) →
  ∀ (toll : ℝ), 0 < toll →
  ∀ v ∈ y.cone (fun _ => s) p,
  ∃ j > (0 : ℝ), ∃ U ≥ (0 : ℝ), (y.Ordinary → U = 0) ∧
  ∀ {a b c ε : ℝ}, 0 < a → a < b → b < c → c < j → 0 < ε →
  ∃ budget > (0 : ℝ),
  ∀ (r : ℕ) {τ : Type} [Fintype τ], Fintype.card τ ≤ N → (k ≠ k' ∨ Subsingleton τ) →
  ∀ (mask : τ → Jordan (Offset.Haar S.n F S.b)),
  ∀ V ∈ nhds (1 : Offset S.n F), ∀ (scoreBound : ℝ),
  ∀ᶠ m in comap Micro.M atTop,
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
  ∀ (q : l.Quake), q.shape = y → q.Toll toll →
  ∀ (P : τ → SeedPatch q s), (∀ i, (P i).mask = mask i) →
    (∀ i, (P i).Snug n r (hood r)) →
    Pairwise (fun i j => (P i).Apart (P j) V) →
  ∀ t ∈ T, ∀ u > U,
  ∀ (bits : TrimBits), bits.scan → bits.work k → bits.work k' →
  ∀ (score : ℝ), |score| ≤ scoreBound →
    D.Inked (f.gears S.chassis) x m bits P t score u v a b c ε budget

def Inquill (l : S.Scope p) : Prop :=
  ∀ (y : S.QuakeShape) (n : ℕ) (B : ℝ),
    ∃ hood, (∀ r, hood r ∈ nhds (1 : Offset S.n F)) ∧ f.InquillOn l y n B hood

lemma Inquill.brisk {f : Fleet R p} {l : S.Scope p} (h : f.Inquill l) : f.Brisk l := by
  intro y n B
  obtain ⟨hood,e,r⟩ := h y n B
  refine ⟨hood,e, ?_⟩
  intro s x k T ht ho c hc v hv
  obtain ⟨j,hj,u,hu,zero,b⟩ := r s x k k 1 ht ho c hc v hv
  refine ⟨_,hj,_,hu,zero, ?_⟩
  intro a b' d ε ha hb hd hj hε
  obtain ⟨_,bu,b⟩ := b ha hb hd hj hε
  refine ⟨_,bu,fun r mask sb => ?_⟩
  filter_upwards [b r (by simp) (.inr inferInstance) (fun _ : Unit => mask)
    _ Filter.univ_mem sb]
  intro m h C i j k l m' n o D hD q hq tq P hp hs t ht u hu bs scan work
  exact h D hD q hq tq (fun _ => P) (fun _ => hp) (fun _ => hs)
    (by intro _ _ ne; exact (ne (Subsingleton.elim ..)).elim) t ht u hu bs scan work work

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
