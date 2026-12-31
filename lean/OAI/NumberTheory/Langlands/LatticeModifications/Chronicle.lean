module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Icing

/-! # Open version of Inquill using given cold bank -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

lemma SeedPatch.clings {l : S.Scope p} {q : l.Quake} {s : Bool}
    (P : SeedPatch q s) (hq : q.Ahead) {u g : ℝ}
    (hu : 0 < u) (hg : 0 < g)
    {v} (h : ∀ i, g ≤ v i) :
    P.Clings u v (u*g) := by
  intro y hy
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast p.property.one_lt.le
  have hn : (q.profile s).Native p (fun _ => u*g) :=
    Profile.Native.const hp (mul_pos hu hg)
  exact (hq.native s _ _ hn).mp (P.root.antitone_shell
    (fun i => mul_le_mul_of_nonneg_left (h i) hu.le) hy)

namespace Fleet

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} (f : Fleet R p)

def Chronicle (l : S.Scope p) : Prop :=
  ∀ (y : S.QuakeShape) (s : Bool) (x : Chip) (k : ℕ)
    {T : Set S.clock.Color}, IsCompact T → (∀ t ∈ T, Ordered p y s t) →
  ∀ (toll : ℝ), 0 < toll →
  ∀ v ∈ y.cone (fun _ => s) p,
  ∃ j > (0 : ℝ), ∃ U ≥ (0 : ℝ), (y.Ordinary → U = 0) ∧
  ∀ {a b c ε : ℝ}, 0 < a → a < b → b < c → c < j → 0 < ε →
  ∃ budget > (0 : ℝ),
  ∀ (n : ℕ) {τ : Type} [Fintype τ] (mask : τ → Jordan (Offset.Haar S.n F S.b))
    (scoreBound : ℝ),
  ∀ᶠ m in comap Micro.M atTop,
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
  ∀ (q : l.Quake), q.shape = y → q.Toll toll →
  ∀ (P : τ → SeedPatch q s), (∀ i, (P i).mask = mask i) →
    (∀ i, (P i).Snug n n Set.univ) →
  ∀ t ∈ T, ∀ u > U,
  ∀ (k' : Fin m.trunc) (multi : Bool), (multi = true → k ≠ k') →
    D.Cold x m (m.coldBank k' multi) P t u v (u*c) →
  ∀ (bits : TrimBits), bits.scan → bits.work k → bits.work k' →
  ∀ (score : ℝ), |score| ≤ scoreBound →
    D.Inked (f.gears S.chassis) x m bits P t score u v a b c ε budget

end Fleet

end OAI.NumberTheory.Langlands.LatticeModifications

