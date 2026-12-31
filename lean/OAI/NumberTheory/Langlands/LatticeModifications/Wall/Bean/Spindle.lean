module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas

/-!
# Blending vertex prices, and forging a Canvas

Paper 4 pressure insertion.
The primitives are priced and etched on a till, at readings projected
from a position. Using any cash convex mixtures as prices gives
both the tie estimate's hypotheses and a guard for every primitive
involved in a chunk bid. A Canvas with a bias in each vertex can take
the role of a Forge if the bias is etched where near-active.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
open Insertion

variable {X B I V Z : Type*} {R : Roster} {S : Shape R} (w : Bean X B I)

/-- The certificate for primitive prices in units u (typically
the till's money). -/
def Etched (D : Till S Z) (π : Z → X) (u : ℝ) (L : B → D.Horizon) : Prop :=
  ∀ b i, D.Etch (L b) (fun z => w.x (π z) b i / u) {z | w.Guard (π z) b i}

section
variable {w} {D : Till S Z} {π : Z → X} {u : ℝ} {L : B → D.Horizon}

lemma Etched.swap {L' : B → D.Horizon}
    (h : w.Etched D π u L) (e : ∀ b, ∀ᶠ i in D.filter, L b i = L' b i) :
    w.Etched D π u L' :=
  fun b i => (h b i).swap (e b)

lemma Etched.rescale (h : w.Etched D π u L)
    {t : ℝ} (cash : Till.Cash (u / t)) (hu : 0 < u) (ht : 0 < t) :
    w.Etched D π t (fun b => (u / t) • L b) := by
  intro b i
  have e : (fun z => w.x (π z) b i / t) =
      (u / t) • fun z => w.x (π z) b i / u := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← mul_div_assoc, div_mul_cancel₀ _ hu.ne']
  rw [e]
  exact (h b i).smul cash (div_nonneg hu.le ht.le)
end

variable [Fintype B]

structure Mix (m : V → B → ℝ) : Prop where
  cash (v b) : Till.Cash (m v b)
  nn (v b) : 0 ≤ m v b
  total (v) : ∑ b, m v b = 1

def blend (m : V → B → ℝ) (u : ℝ) (x : X) (v : V) (i : I) : ℝ :=
  ∑ b, m v b * (w.x x b i / u)

variable {w} {m : V → B → ℝ} {u ε P : ℝ} {T : V → I → ℝ}
variable {D : Till S Z} {L : B → D.Horizon} {π : Z → X}

lemma Etched.blend (h : w.Etched D π u L) (hm : Mix m)
    (v : V) (i : I) :
    D.Etch (∑ b, m v b • L b) (fun z => w.blend m u (π z) v i)
      {z | ∀ b, w.Guard (π z) b i} := by
  have e : (fun z => w.blend m u (π z) v i) =
      ∑ b, m v b • fun z => w.x (π z) b i / u := by
    funext z
    rw [Finset.sum_apply]; rfl
  rw [e]
  exact Till.etch_sum fun b _ =>
    ((h b i).smul (hm.cash v b) (hm.nn v b)).mono fun z hz => hz b

lemma blend_mul (hu : 0 < u) (x : X) (v : V) (i : I) :
    w.blend m u x v i * u = ∑ b, m v b * w.x x b i := by
  rw [blend, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, div_mul_cancel₀ _ hu.ne']

lemma Mix.between (hm : Mix m) (hu : 0 < u) (x : X) :
    w.Between x u (w.blend m u x) := by
  intro v i
  have ne : (Finset.univ : Finset B).Nonempty := by
    by_contra emp
    have := hm.total v
    rw [Finset.not_nonempty_iff_eq_empty.mp emp,Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image _ (fun b => w.x x b i) ne
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image _ (fun b => w.x x b i) ne
  rw [blend_mul hu]
  have c (r : ℝ) : r = ∑ b, m v b * r := by rw [← Finset.sum_mul, hm.total, one_mul]
  refine ⟨a,b,(c _).le.trans (Finset.sum_le_sum ?_), (Finset.sum_le_sum ?_).trans (c _).ge⟩
  · exact fun c hc => mul_le_mul_of_nonneg_left (ha c hc) (hm.nn v c)
  · exact fun c hc => mul_le_mul_of_nonneg_left (hb c hc) (hm.nn v c)

variable [Fintype V] [Fintype I] [LinearOrder I]

lemma Etched.near (h : w.Etched D π u L) (hm : Mix m) (hw : w.Law)
    (t : w.Trial T ε P u)
    (v : V) (i : I) :
    D.Etch (∑ b, m v b • L b) (fun z => w.blend m u (π z) v i)
      {z | (v,i) ∈ Forest.near T (w.blend m u (π z)) ε} :=
  (h.blend hm v i).mono fun _ hz => hw.guard t (hm.between t.money _) hz

variable {J C : Type*} [Fintype J] [Fintype C] [LinearOrder J] [LinearOrder C]

def forge (w : Bean X B I) (π : Z → X) (c : Canvas J C V I)
    (m : V → B → ℝ) (u : ℝ) (bias : Z → V → ℝ) : Forge Z J C :=
  ⟨fun z => c.grid (bias z) (w.blend m u (π z))⟩


variable [Nonempty C] {c : Canvas J C V I} {bias : Z → V → ℝ}

omit [Fintype I] [LinearOrder J] [LinearOrder C] [Nonempty C] in
lemma Law.canvas (hw : w.Law) (s : c.Small)
    (t : w.Trial c.T c.ε P u) (hm : Mix m)
    (dim : c.d + 1 = w.F.r + Fintype.card V) (x : X) :
    c.Test w.F w.K (w.blend m u x) (w.ready c.T P u x) :=
  ⟨s, dim, hw.test t (hm.between t.money x)⟩

lemma Etched.forge
    (h : w.Etched D π u L) (d : D.Good) (hm : Mix m) (hw : w.Law)
    (s : c.Small) (t : w.Trial c.T c.ε P u)
    (cT : ∀ v i, Till.Cash (c.T v i)) (cσ : Till.Cash c.σ) (cδ : Till.Cash c.δ)
    {H : D.Horizon}
    (bonus : ∀ v i j,
      D.Etch (H - ∑ b, m v b • L b) (fun z => bias z v)
        ((w.forge π c m u bias).zone c.τ j (c.label.symm (v,i)))) :
    (w.forge π c m u bias).Good D (fun _ => c.σ • H) c.τ where
  nonneg := s.tau
  etch j color := by
    obtain ⟨⟨v,i⟩,rfl⟩ := c.label.symm.surjective color
    have base := (bonus v i j).add (((h.near hm hw t v i).mono
      (fun _ hz => s.near_of_close hz)).add (d.etch_const (cT v i).neg))
    rw [add_zero, sub_add_cancel] at base
    have ans := (base.smul cσ s.sigma.le).add (d.etch_const
      (cδ.mul (Till.Cash.nat (Shift.weight j (c.label.symm (v,i))))))
    rw [add_zero] at ans
    convert ans using 1
    funext z
    exact c.cost_label _ _ j v i

/-- Unbiased case (e.g. one vertex). -/
lemma Etched.forge_zero
    (h : w.Etched D π u L) (d : D.Good) (hm : Mix m) (hw : w.Law)
    (s : c.Small) (t : w.Trial c.T c.ε P u)
    (cT : ∀ v i, Till.Cash (c.T v i)) (cσ : Till.Cash c.σ) (cδ : Till.Cash c.δ)
    {H : D.Horizon}
    (e : ∀ v, H = ∑ b, m v b • L b) :
    (w.forge π c m u 0).Good D (fun _ => c.σ • H) c.τ :=
  h.forge d hm hw s t cT cσ cδ (fun v _ _ => by rw [e v, sub_self]; exact Till.etch_zero)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
