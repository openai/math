module

public import OAI.NumberTheory.Langlands.RSAssemble
public import OAI.NumberTheory.Langlands.EulerData.LocalFactor
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Weak functional equations: translation, cancellation, and padding

We need the quasi-multiplicative formal algebra of weak FE. The padding method,
using binary Eisenstein series to reach all ranks from balanced ones, is
boiled down here to a zigzag induction.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.RS

variable {F : Type} [Field F] [NumberField F]

namespace WeakAt

variable {S : Finset (FinPlace F)} {D D' E E' : EulerData F} {γ γ' : Place F → MerUnits}

theorem translate (h : WeakAt S D E γ) (z : ℂ) :
    WeakAt S (D.translate z) (E.translate (-z))
      (fun v => MerUnits.translate z (γ v)) := by
  refine ⟨h.left.translate _, h.rightCont.translate _, ?_⟩
  rw [h.left.L_translate, h.rightCont.L_translate, h.eqn, map_mul, map_prod,
    MerUnits.translate_reflect, MerUnits.reflect_translate, sub_eq_add_neg]

theorem of_mul_left (h : WeakAt S (D * D') (E * E') (γ * γ')) (h' : WeakAt S D' E' γ') :
    WeakAt S D E γ := by
  have hd := h.left.of_mul h'.left
  have he := h.rightCont.of_mul h'.rightCont
  refine ⟨hd, he, mul_right_cancel (b := D'.L) ?_⟩
  rw [← hd.L_mul h'.left, h.eqn, he.L_mul h'.rightCont, map_mul, h'.eqn]
  simp only [Pi.mul_apply, Finset.prod_mul_distrib]
  ac_rfl

theorem congr (h : WeakAt S D E γ) (hd : D.roots = D'.roots) (he : E.roots = E'.roots)
    (hp : ∏ v ∈ Place.withInfinite S, γ v = ∏ v ∈ Place.withInfinite S, γ' v) :
    WeakAt S D' E' γ' :=
  ⟨h.left.congr_roots hd, h.rightCont.congr_roots he, by
    rw [← h.left.L_eq_of_roots hd, ← h.rightCont.L_eq_of_roots he, ← hp, h.eqn]⟩

end WeakAt

/-- Candidate weak FE data. -/
@[ext]
structure Datum (F : Type) [Field F] [NumberField F] where
  fwd : EulerData F
  bwd : EulerData F
  gamma : Place F → MerUnits

namespace Datum

def translate (A : Datum F) (z : ℂ) : Datum F :=
  ⟨A.fwd.translate z, A.bwd.translate (-z), fun v => (A.gamma v).translate z⟩

instance : Mul (Datum F) :=
  ⟨fun A B => ⟨A.fwd * B.fwd, A.bwd * B.bwd, A.gamma * B.gamma⟩⟩

/-- Weak FE for all sufficiently large exceptional sets. -/
def Good (A : Datum F) : Prop :=
  ∀ᶠ S in atTop, WeakAt S (A.fwd.omit S) (A.bwd.omit S) A.gamma

variable {A B : Datum F}

theorem Good.translate (h : A.Good) (z : ℂ) : (A.translate z).Good := by
  filter_upwards [h] with S hS
  simpa only [Datum.translate, EulerData.omit_translate] using hS.translate z

theorem Good.of_translate {z} (h : (A.translate z).Good) : A.Good := by
  have : (A.translate z).translate (-z) = A := by
    simp [Datum.translate, EulerData.translate_translate]
  exact this ▸ h.translate (-z)

theorem Good.of_mul_left (h : (A * B).Good) (h' : B.Good) : A.Good := by
  filter_upwards [h, h'] with S hS hS'
  refine WeakAt.of_mul_left ?_ hS'
  rw [← EulerData.omit_mul, ← EulerData.omit_mul]
  exact hS

private theorem eventually_omit {D E : EulerData F}
    (h : D.roots =ᶠ[cofinite] E.roots) :
    ∀ᶠ S in atTop, (D.omit S).roots = (E.omit S).roots := by
  have hs : {v | D.roots v ≠ E.roots v}.Finite := h
  filter_upwards [eventually_ge_atTop hs.toFinset] with S hS
  funext v
  rw [EulerData.roots_omit, EulerData.roots_omit]
  split
  · rfl
  · rename_i hv
    exact of_not_not (fun hn => hv (hS (hs.mem_toFinset.mpr hn)))

theorem Good.congr (h : A.Good) (hd : A.fwd.roots =ᶠ[cofinite] B.fwd.roots)
    (he : A.bwd.roots =ᶠ[cofinite] B.bwd.roots) (hg : A.gamma = B.gamma) :
    B.Good := by
  filter_upwards [h, eventually_omit hd, eventually_omit he] with _ h hd he
  exact h.congr hd he (by rw [hg])

theorem Good.fwd (h : A.Good) : A.fwd.HasContinuation := by
  obtain ⟨S,hS⟩ := h.exists
  exact hS.left.of_omit

theorem Good.bwd (h : A.Good) : A.bwd.HasContinuation := by
  obtain ⟨S,hS⟩ := h.exists
  exact hS.rightCont.of_omit

def correction (A : Datum F) (v : Place F) : MerUnits :=
  A.gamma v * A.fwd.localFactor v / (A.bwd.localFactor v).reflect 1

private def bare (D : EulerData F) := D.L * D.archFactor

private theorem omit_eq {D : EulerData F} (hc : D.HasContinuation)
    (S : Finset (FinPlace F)) :
    (D.omit S).L = bare D / ∏ v ∈ Place.withInfinite S, D.localFactor v := by
  rw [hc.L_omit, Place.prod_withInfinite]
  simp only [EulerData.localFactor_finite, EulerData.localFactor_infinite, bare,
    EulerData.archFactor_eq_prod, mul_div_mul_right_eq_div]

theorem Good.at_iff (h : A.Good) (S : Finset (FinPlace F)) :
    WeakAt S (A.fwd.omit S) (A.bwd.omit S) A.gamma ↔
      A.fwd.L * A.fwd.archFactor = (A.bwd.L * A.bwd.archFactor).reflect 1 *
        ∏ v ∈ Place.withInfinite S, A.correction v := by
  refine Iff.trans (b := (A.fwd.omit S).L =
    (A.bwd.omit S).L.reflect 1 * ∏ v ∈ Place.withInfinite S, A.gamma v)
    ⟨fun h => h.eqn, fun he => ⟨h.fwd.omit _, h.bwd.omit _, he⟩⟩ ?_
  rw [omit_eq h.fwd, omit_eq h.bwd, map_div, map_prod, div_eq_iff_eq_mul]
  simp only [correction, Finset.prod_inv_distrib, Finset.prod_mul_distrib, bare, div_eq_mul_inv]
  apply iff_of_eq
  congr 1
  ac_rfl

theorem Good.finish (h : A.Good) (hc : ∀ᶠ v in cofinite, A.correction v = 1) :
    A.fwd.L * A.fwd.archFactor = (A.bwd.L * A.bwd.archFactor).reflect 1 * ∏ᶠ v, A.correction v := by
  have hf : (Function.mulSupport A.correction).Finite := hc
  obtain ⟨S,hS,hSf⟩ :=
    (h.and (Place.tendsto_withInfinite.eventually (eventually_ge_atTop hf.toFinset))).exists
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := Place.withInfinite S)]
  · exact (h.at_iff _).mp hS
  · exact fun _ hv => hSf (hf.mem_toFinset.mpr hv)

theorem Good.at_good (h : A.Good) (S : Finset (FinPlace F))
    (hg : ∀ v ∉ S, A.gamma (.finite v) =
      (A.bwd.localFinite v).reflect 1 / A.fwd.localFinite v) :
    WeakAt S (A.fwd.omit S) (A.bwd.omit S) A.gamma := by
  have hf : Function.mulSupport A.correction ⊆ (Place.withInfinite S : Set (Place F)) := by
    rintro (v|v) hv
    · change Place.finite v ∈ Place.withInfinite S
      rw [Place.finite_mem_withInfinite]
      by_contra hn
      exact hv (by simp [correction, hg v hn])
    · exact Place.infinite_mem_withInfinite ..
  apply (h.at_iff _).mpr
  rw [← finprod_eq_prod_of_mulSupport_subset _ hf]
  exact h.finish ((Place.withInfinite S).finite_toSet.subset hf)

end Datum

/-- Reduce all ranks (first ≥ second) to the balanced cases and binary padding.
`C` models the class of cusps; padding is the weak FE with an Eisenstein series in the
second variable. -/
theorem zigzag {C : ℕ → Type*} (D : ∀ {n m}, C n → C m → Datum F)
    (hne : ∀ n, 0 < n → Nonempty (C n))
    (base : ∀ (b : Balanced) (m), 0 < m → ∀ (x : C (b.rank m)) (y : C m), (D x y).Good)
    (pad : ∀ (b : Balanced) (p q), 0 < p → 0 < q →
      ∀ (x : C (b.rank (p+q))) (y : C p) (z : C q),
        ∃ s t : ℂ, ((D x y).translate s * (D x z).translate t).Good)
    (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (x : C n) :
    ∀ y : C m, (D x y).Good := by
  let P (k) := ∀ y : C k, (D x y).Good
  have step (b : Balanced) (p q) (hp : 0 < p) (hq : 0 < q)
      (h : b.rank (p+q) = n) (ih : P q) : P p := by
    intro y
    obtain ⟨z⟩ := hne _ hq
    subst n
    obtain ⟨s,t,h⟩ := pad b p q hp hq x y z
    exact Datum.Good.of_translate (h.of_mul_left ((ih z).translate _))
  have balanced (b : Balanced) (p) (hp : 0 < p) (h : b.rank p = n) : P p := by
    subst n
    exact base b p hp x
  change P m
  induction hmn using Nat.decreasingInduction with
  | self => exact balanced .equal _ hm rfl
  | @of_succ m hmn ih =>
    rcases (show m.succ ≤ n from hmn).eq_or_lt with h|h
    · exact balanced .adj _ hm h
    let k := n - (m+1)
    have hk : 0 < k := Nat.sub_pos_of_lt h
    exact step .adj m k hm hk (by change (m+k)+1 = n; omega)
      (step .equal k (m+1) hk (Nat.succ_pos _) (by change k+(m+1) = n; omega)
        (ih (Nat.succ_pos _)))

end OAI.NumberTheory.Langlands.RS
