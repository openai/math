module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.Sheet.Fork
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.JensenTest.AC
import OAI.NumberTheory.Langlands.JensenTest.AC.Score

/-!
# Varying sheets

A family of sheets is analytic if represented in fixed format with
harmonic scores and analytically varying entries.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.JensenTest

open Tensor

variable {Ω X A B C : Type}

/-- Sheets with harmonic scores and entries in `P`. -/
def Hol (J : JensenTest Ω) (P : (Ω → A) → Prop)
    (x : Ω → Sheet X A) : Prop :=
  ∃ (α : Type) (_ : Countable α) (F : Format X α)
    (σ : Ω → α → ℝ) (hs : ∀ z, F.LocalSum (σ z))
    (v : Ω → α → A),
    (∀ i, (fun z => σ z i) ∈ J.h) ∧
    (∀ i, P (fun z => v z i)) ∧
    x = fun z => .mk ⟨F,σ z,hs z⟩ (v z)

namespace Hol

variable {J : JensenTest Ω} {P : (Ω → A) → Prop} {Q : (Ω → B) → Prop}
  {x : Ω → Sheet X A} {y : Ω → Sheet X B}

lemma const (x : Sheet X A) (h : ∀ a, P (fun _ => a)) :
    J.Hol P (fun _ => x) := by
  induction x using Sheet.inductionOn with
  | mk s v =>
    exact ⟨_, ‹_›, s.fmt, fun _ => s.score, fun _ => s.valid,
      fun _ => v, fun i => J.const_mem _, fun i => h _, rfl⟩

lemma map (hx : J.Hol P x) (f : Ω → A → B)
    (h : ∀ a, P a → Q (fun z => f z (a z))) :
    J.Hol Q (fun z => (x z).map (f z)) := by
  obtain ⟨α,_,F,σ,hs,v,hσ,hv,rfl⟩ := hx
  exact ⟨_,‹_›,F,σ,hs, fun z i => f z (v z i), hσ,
    fun i => h _ (hv i), funext fun _ => Sheet.map_mk ..⟩

lemma shift (hx : J.Hol P x) {c} (hc : c ∈ J.h) :
    J.Hol P (fun z => (x z).shift (c z)) := by
  obtain ⟨α,_,F,σ,hs,v,hσ,hv,rfl⟩ := hx
  exact ⟨_,‹_›,F, fun z i => σ z i + c z, fun z => (hs z).add (.const _),
    v, fun i => J.h.add_mem (hσ i) hc, hv, funext fun _ => Sheet.shift_mk ..⟩

lemma zip (hx : J.Hol P x) (hy : J.Hol Q y)
    {R : (Ω → C) → Prop} (f : A → B → C)
    (h : ∀ a b, P a → Q b → R (fun z => f (a z) (b z))) :
    J.Hol R (fun z => (x z).zipWith (y z) f) := by
  obtain ⟨α,_,F,σ,hs,v,hσ,hv,rfl⟩ := hx
  obtain ⟨β,_,G,τ,ht,w,hτ,hw,rfl⟩ := hy
  exact ⟨_, inferInstance, F.prod G, _, fun z => (hs z).prod (ht z),
    fun z i => f (v z i.1) (w z i.2),
    fun i => J.h.add_mem (hσ i.1) (hτ i.2), fun i => h _ _ (hv i.1) (hw i.2),
    funext fun _ => Sheet.zipWith_mk ..⟩

lemma support (hx : J.Hol P x) (z z' : Ω) : (x z).support = (x z').support := by
  obtain ⟨α,_,F,σ,hs,v,hσ,hv,rfl⟩ := hx
  simp

lemma direct {ι : Type} [Countable ι] {s : Finset X} (hs : s.Nonempty)
    {x : ι → Ω → Sheet X A} (hx : ∀ i, J.Hol P (x i))
    (on : ∀ z i, (x i z).support ⊆ s) :
    J.Hol P (fun z => Sheet.direct s hs _ (on z)) := by
  unfold Hol at hx
  choose α _ F σ H v hσ hv e using hx
  have eqn := funext e
  subst x
  have hF i : (F i).On s :=
    Format.on_iff.mpr (by simpa using on J.center i)
  exact ⟨_, inferInstance, .direct s hs F hF, _,
    fun z => .direct s hs hF (fun i => H i z), fun z j => v j.1 z j.2,
    fun j => hσ j.1 j.2, fun j => hv j.1 j.2, funext fun _ => Sheet.direct_mk ..⟩

lemma fork (hx : J.Hol P x) {y : Ω → Sheet X A} (hy : J.Hol P y) (s : Finset X) :
    J.Hol P (fun z => Sheet.fork s (x z) (y z)) := by
  by_cases h : s.Nonempty ∧ (x J.center).support ⊆ s ∧ (y J.center).support ⊆ s
  · let f (b : Bool) (z : Ω) := bif b then y z else x z
    have hf b : J.Hol P (f b) := by cases b; exact hx; exact hy
    have on z b : (f b z).support ⊆ s := by
      rw [(hf b).support z J.center]
      cases b; exact h.2.1; exact h.2.2
    have eqn z : Sheet.fork s (x z) (y z) = Sheet.direct s h.1 _ (on z) :=
      Sheet.fork_def h.1 (on z false) (on z true)
    rw [funext eqn]
    exact direct h.1 hf on
  · have eqn z : Sheet.fork s (x z) (y z) = x z := by
      unfold Sheet.fork
      exact dite_eq_right (by rw [hx.support z J.center,hy.support z J.center]; exact h)
    rwa [funext eqn]

end Hol

theorem AC.cost [ScoreAPI] [SheetAPI]
    [TopologicalSpace Ω] [Nonempty X] {K : Type} [NormedField K]
    {J : JensenTest Ω} {R : Subalgebra K (Ω → K)} (h : J.AC R)
    {p : Price X K} {τ : Tariff K}
    (hp : p.Law τ) (side : τ.side = 0) (ab : ∀ x, τ.abs x = ‖x‖)
    {x : Ω → Sheet X K} (hx : J.Hol (· ∈ R) x)
    {g : Ω → ℝ} (hg : HasBound g)
    (le : ∀ z, p.cost (x z) ≤ g z) :
    p.cost (x J.center) ≤ J.source g := by
  obtain ⟨α,_,F,σ,hs,v,hσ,hv,rfl⟩ := hx
  simp only [hp.sheet.cost_mk] at le ⊢
  exact h.total hp side ab F hv hs hσ hg le

end OAI.NumberTheory.Langlands.JensenTest
