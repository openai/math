module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Flight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Booth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Foil
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Assembly of a market in the post incidence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Reactor ED bip
open scoped Ac

inductive Stamp where
  | pos (j : Bool)
  | neg (k : Bool)
  | middle

def Prices.width (p : Prices) : Stamp → W₂
  | .pos j => p.U j
  | .neg k => p.V k
  | .middle => p.W

def Prices.count (p : Prices) : Stamp → ℕ
  | .pos j => p.m j
  | .neg k => p.n k
  | .middle => p.r

/-- Incidence with a collection of offers on the edges and vertices.
Lattice certificate "for sale" converts to a landing
by putting cash values on the offers. -/
structure Bazaar {Z : Type} [Lattice Z] [Bot Z]
    (b : Incidence Z) (offer : Stamp → Z → Z → Prop) : Prop where
  disjoint (j) : b.P j ⊓ b.R = ⊥
  pos (j) : offer (.pos j) ⊥ (b.P j)
  neg (k) : offer (.neg k) ⊥ (b.J k)
  cross {j k} : Edge j k →
    ∃ Y, Y ⊓ b.R = Y ∧
      b.T j k ⊓ (b.P j ⊔ Y) = b.T j k ∧
      b.T j k ⊓ b.R = b.J k ∧
      offer (.pos j) (b.J k) (b.T j k) ∧
      offer (.pos j) Y (b.P j ⊔ Y) ∧
      offer .middle (b.T j k ⊓ b.P j) (b.P j) ∧
      offer .middle (b.J k) Y

variable {G D : Ac.{0}} [Abel G] [Abel D]

section

variable {R : G} (P J : Sb R) (h : Mor R R)

private lemma cross_right :
    cross P J h ⊓ Sb.prod ⊥ ⊤ = Sb.prod ⊥ J := by
  apply Sb.ext
  intro z
  rw [← pair_eta z]
  by_cases e : fst.act z = 0 <;> simp only [Sb.mem_inf, Sb.mem_prod, fst_pair, snd_pair,
      mem_cross, Sb.mem_bot] <;> simp [e]

private lemma cross_ker :
    cross P J h ⊓ P.prod ⊥ = (P ⊓ h.pull J).prod ⊥ := by
  apply Sb.ext
  intro z
  rw [← pair_eta z]
  simp only [Sb.mem_inf, Sb.mem_prod, fst_pair, snd_pair, mem_cross, Sb.mem_bot, Mor.mem_pull]
  by_cases e : snd.act z = 0 <;> simp [e]
  tauto

private lemma cross_small :
    cross P J h ≤ P.prod (J ⊔ h.push P) := by
  intro z
  rw [← pair_eta z, mem_cross, Sb.mem_prod, fst_pair, snd_pair]
  rintro ⟨hp, hj⟩
  refine ⟨hp, Sb.mem_sup_iff.mpr ⟨_, hj, ?_⟩⟩
  rw [sub_sub_cancel]
  exact ⟨_, hp, rfl⟩

private lemma cross_zero :
    cross ⊥ J h = Sb.prod ⊥ J := by
  apply Sb.ext
  intro z
  rw [← pair_eta z, mem_cross, Sb.mem_prod, fst_pair, snd_pair]
  by_cases e : fst.act z = 0 <;> simp [e]

end

lemma Booth.bazaar {Y : G} {s : K0 →+* Mor Y Y} {sale : Sales Y} (h : Booth s sale)
    {r : Col} {p : Prices} (w : Station (r.eval Y))
    (post : LocalPost (sale r) p w.P w.J w.h)
    (repr : ∀ j k, ∃ M, w.h j k = r.lin r s M) :
    Bazaar w.furnace
      (fun t K H ↦ sale (r.plus r) K H (p.count t) (p.width t)) := by
  constructor <;> simp only [Station.furnace, Prices.count, Prices.width]
  · simp [← Sb.prod_inf]
  · intro j
    simpa using h.left ⊥ (post.vertexP j)
  · intro k
    simpa using h.right ⊥ (post.vertexJ k)
  · intro j k e
    refine ⟨Sb.prod ⊥ (w.J k ⊔ (w.h j k).push (w.P j)), ?_⟩
    rw [← Sb.prod_sup, sup_bot_eq, bot_sup_eq, cross_ker]
    refine ⟨by simp [← Sb.prod_inf], inf_eq_left.mpr (cross_small ..),
      cross_right .., ?_, h.left _ (post.vertexP j),
      h.left _ (post.edgeP e), h.right _ (post.edgeJ e)⟩
    obtain ⟨M, eq⟩ := repr j k
    rw [← cross_zero _ (w.h j k), eq]
    exact h.shear M (h.left _ (post.vertexP j))

lemma Foil.bazaar {Λ : Type} {X : Λ → G} {Y : D} {f : Assembly X Y}
    {s : ∀ l, K0 →+* Mor (X l) (X l)} {t : K0 →+* Mor Y Y}
    (hf : Foil s t f) {z : Col}
    (b : ∀ l, Incidence (Sb (z.eval (X l))))
    {o : ∀ l, Stamp → Sb (z.eval (X l)) → Sb (z.eval (X l)) → Prop}
    (hb : ∀ l, Bazaar (b l) (o l))
    (offer : Stamp → Sb (z.eval Y) → Sb (z.eval Y) → Prop)
    (pass : ∀ a K H, (∀ l, o l a (K l) (H l)) → offer a (f z K) (f z H)) :
    Bazaar (Incidence.lim (f z) b) offer := by
  constructor <;> simp only [Incidence.lim]
  · intro j
    rw [← hf.inf, ← hf.bot z]
    exact congrArg (f z) (funext fun l ↦ (hb l).disjoint j)
  · intro j
    rw [← hf.bot z]
    exact pass _ _ _ fun l ↦ (hb l).pos j
  · intro k
    rw [← hf.bot z]
    exact pass _ _ _ fun l ↦ (hb l).neg k
  · intro j k e
    choose v a d r x y u w using fun l ↦ (hb l).cross e
    refine ⟨f z v, ?_⟩
    rw [← hf.sup, ← hf.inf, ← hf.inf, ← hf.inf, ← hf.inf]
    exact ⟨congrArg _ (funext a), congrArg _ (funext d), congrArg _ (funext r),
      pass _ _ _ x, pass _ _ _ y, pass _ _ _ u, pass _ _ _ w⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
