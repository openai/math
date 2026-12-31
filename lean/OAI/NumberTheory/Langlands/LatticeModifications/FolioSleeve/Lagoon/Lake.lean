module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Spring

/-!
# Inner estimates in a spring
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology


variable {I : Type}

structure Lake (U : UFrame I) (N : I → Ac.{0}) [∀ i, Tensor (N i)]
    (S : Scheme) (d : Draft) (p : Delta) (T : Tray) (F : Face) (q : Budget)
    extends Fountain U N p T F S.arity where
  spring : Spring S d p T F
  bundle : ∀ᶠ i in U.f, BundleWeave S T (c i) (w i) (w₀ i)
  cold_eq : cold = ice S T
  floor_gap : p.ε ≤ q.e/3
  ceiling_gap : fanCost p.n * p.ε < q.e/3

namespace Lake

variable {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {S : Scheme} {d : Draft} {p : Delta} {T : Tray} {F : Face} {q : Budget}
    (l : Lake U N S d p T F q)
variable {s : ℕ} {t : Token} {X A B : Tokens}

abbrev b (i) := S.book d (l.w i)

def weight (X : Tokens) (i) := (l.c i).rank ((l.b i).v X)

def salary (X : Tokens) (i) := credit (l.c i) (l.w i) (S.cell d X)

variable (h : Balloon T F s t p.R X)
include h

lemma start :
    ∀ᶠ i in U.f, l.weight X i = l.rank X.pay i ∧ l.salary X i = l.weight X i :=
  l.bundle.mono fun _ z =>
    ⟨congrArg _ (l.spring.legible.page_plain z.flat h.valid h.plain),
     credit_plain z.stock (l.spring.legible.fits h.valid) (S.dust_plain d h.plain)⟩

variable (a : Stow T s t X A)
include a

lemma lower :
    ∀ᶠ i in U.f,
      l.rank X.pay i - q.e/3 * (l.r i).rate t.pay ≤ l.salary (X ∪ A) i := by
  rcases A.eq_empty_or_nonempty with rfl | n
  · filter_upwards [l.start h] with i ⟨e,f⟩
    rw [union_empty,f,e]
    exact sub_le_self _ (mul_nonneg (p.epos.le.trans l.floor_gap) (RateCard.pos ..).le)
  obtain ⟨v⟩ := l.spring.tow h a n
  have g : v.Pool (S.cell d X).A := by
    rw [S.cell_plain _ h.plain]
    exact l.spring.pool h a v
  filter_upwards [l.start h,l.floor g (S.join d ⟨a.disj,rfl⟩)
    (l.spring.legible.fits (union_subset h.valid a.valid))] with i ⟨e,f⟩ k
  rw [←e,←f]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right l.floor_gap (RateCard.pos ..).le) _).trans k.1

variable [Couple]

lemma upper :
    ∀ᶠ i in U.f,
      l.weight (X ∪ A) i - l.rank X.pay i ≤ q.e/3 * (l.r i).rate t.pay := by
  rcases A.eq_empty_or_nonempty with rfl | n
  · filter_upwards [l.start h] with i ⟨e,_⟩
    rw [union_empty,e,sub_self]
    exact mul_nonneg (p.epos.le.trans l.floor_gap) (RateCard.pos ..).le
  obtain ⟨v⟩ := l.spring.tow h a n
  obtain ⟨_,y,z⟩ := l.spring.spout h a v
  have e : S.cell d (X ∪ A) = raised X.pay (S.cell d A) := by
    rw [Scheme.cell,S.base_union,S.dust_union,S.base_plain _ h.plain,
      S.dust_plain _ h.plain,empty_union]; rfl
  simp only [weight,b,Scheme.book]
  exact e.symm ▸ l.ceiling y (l.cold_eq.symm ▸ z) l.ceiling_gap

lemma close :
    ∀ᶠ i in U.f,
      |l.weight (X ∪ A) i / (l.r i).rate t.pay -
        l.rank X.pay i / (l.r i).rate t.pay| ≤ q.e/3 := by
  filter_upwards [l.stock,l.upper h a,l.lower h a] with i z u d
  rw [←sub_div,abs_div,abs_of_pos (RateCard.pos ..),div_le_iff₀ (RateCard.pos ..)]
  exact abs_sub_le_iff.mpr ⟨u,sub_le_comm.mp (d.trans (credit_le z))⟩

lemma high (b : Stow T s t X B) (j : Disjoint A B) :
    ∀ᶠ i in U.f,
      High (l.c i) ((l.b i).mul (X ∪ A) B (X ∪ A ∪ B)) (q.e * (l.r i).rate t.pay) := by
  have x := union_subset h.valid a.valid
  rcases B.eq_empty_or_nonempty with rfl | n
  · filter_upwards [l.bundle] with i z
    rw [union_empty]
    have k := z.studio l.spring.legible
    exact (High.empty k.meter k.valid x).mono (mul_nonneg q.positive.le (RateCard.pos ..).le)
  obtain ⟨v⟩ := l.spring.tow h b n
  have g : v.Pool (S.cell d (X ∪ A)).A := l.spring.basin h a b j v
  filter_upwards [l.stock,l.upper h a,l.lower h a,
    l.floor g (S.join d ⟨disjoint_union_left.mpr ⟨b.disj,j⟩,rfl⟩)
      (l.spring.legible.fits (union_subset x b.valid))] with i z u d k
  refine (high_tall z.workshop.toMeter).mpr (k.2.mono ?_)
  change l.weight (X ∪ A) i - _ ≤ l.salary (X ∪ A) i - _
  linarith only [u,d,mul_le_mul_of_nonneg_right l.floor_gap ((l.r i).pos t.pay).le]

lemma sized {y : ℝ} (v : |l.σ s (width X.pay) - y| ≤ q.e/3) (b : |y| ≤ q.M-q.e) :
    ∀ᶠ i in U.f,
      Sized q (l.weight (X ∪ A) i / (l.r i).rate t.pay) y := by
  have k : 0 < q.e/3 := p.epos.trans_le l.floor_gap
  filter_upwards [l.close h a,
    (l.unary h.hit).eventually (Metric.ball_mem_nhds _ k)] with i c d
  rw [Real.dist_eq] at d
  have e := (abs_sub_le ..).trans (add_le_add c ((abs_sub_le ..).trans (add_le_add d.le v)))
  have r := e.trans (show _ ≤ q.e by linarith only)
  refine ⟨r, ?_, by linarith⟩
  rw [abs_le] at r b ⊢
  constructor <;> linarith only [r,b]

omit h a

lemma sonde (σ : ℕ → (Col → ℝ) → ℝ)
    (k : ∀ {s t X}, Balloon T F s t p.R X →
      |l.σ s (width X.pay) - σ s (Tokens.widthR X)| ≤ q.e/3 ∧
      |σ s (Tokens.widthR X)| ≤ q.M-q.e) :
    ∀ᶠ i in U.f,
      Sonde T F p.R (T.weaveBook (l.w₀ i)) (l.c i) (l.r i) σ q →
      Sonde T F p.R (l.b i) (l.c i) (l.r i) σ q := by
  have z : ∀ᶠ i in U.f, ∀ s ∈ F.slots, ∀ t ∈ T.kit.tokens,
      ∀ X ∈ T.kit.tokens.powerset, Balloon T F s t p.R X →
      ∀ A ∈ T.kit.tokens.powerset, Stow T s t X A →
        Sized q (l.weight (X ∪ A) i / (l.r i).rate t.pay) (σ s (Tokens.widthR X)) ∧
        ∀ B ∈ T.kit.tokens.powerset, Stow T s t X B → Disjoint A B →
          High (l.c i) ((l.b i).mul (X ∪ A) B (X ∪ A ∪ B)) (q.e * (l.r i).rate t.pay) := by
    simp only [eventually_all_finset,eventually_imp_distrib_left,eventually_and]
    exact fun _ _ _ _ _ _ h _ _ a =>
      ⟨l.sized h a (k h).1 (k h).2, fun _ _ => l.high h a⟩
  filter_upwards [z,l.bundle] with i f g old
  refine ⟨g.studio l.spring.legible, ?_, ?_, ?_⟩
  · exact fun h a => (f _ h.active _ (Spring.mem h) _ (mem_powerset.mpr h.valid)
      h _ (mem_powerset.mpr a.valid) a).1
  · exact fun h a b => (f _ h.active _ (Spring.mem h) _ (mem_powerset.mpr h.valid)
      h _ (mem_powerset.mpr a.valid) a).2 _ (mem_powerset.mpr b.valid) b
  · exact fun h a j =>
      (g.paper l.spring.legible).high j a.valid a.plain (old.plain h a j)

end Lake

end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
