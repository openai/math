module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCx
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import Mathlib.Data.Finset.Sort

/-!
# Punctured-polydisc interface

Input for the stalk calculation on a normal crossings pair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Punctured

open TopologicalSpace Function Form

variable {I : Type}

abbrev Powers (S : Finset I) (m : ℤ) :=
  {s : Finset I // s ⊆ S ∧ (s.card : ℤ) = m}

def wedge [LinearOrder I] {M : Type*} [Monoid M] (t : I → M) (s : Finset I) : M :=
  ((s.sort (· ≤ ·)).map t).prod

variable {X : Type} [TopologicalSpace X] [Plots X]
  {U : Opens X}

def gen [LinearOrder I] {S : Finset I} {m : ℤ}
    (t : I → Form X U) (s : Powers S m) : (cx X U).H m :=
  cls m (wedge t s.val)

/-- The dlog wedges form a basis, on which conjugation acts by a sign. -/
structure Basis [Fintype I] [LinearOrder I] (S : Finset I)
    (t : I → Form X U) (m : ℤ) : Prop where
  bijective : Bijective (fun v : Powers S m → ℂ => ∑ s, v s • gen t s)
  conj (s : Powers S m) : barCx.H m (gen t s) = Cx.sign m • gen t s

/-- The smooth form is dlog of the indicated function. -/
def IsDlog (α : Form X U) (z : X → ℂ) : Prop :=
  ∃ (hz : SmoothOn z U) (hn : ∀ x ∈ U, z x ≠ 0), α = dlog z hz hn

/-- Model region in coordinate space: polydisc minus selected coordinates' zero sets. -/
def region {ι : Type} [Fintype ι] {S : Finset I} (f : S → ι) (a : ι → ℂ) (r : ℝ) :=
  {z ∈ Metric.ball a r | ∀ i : S, z (f i) ≠ 0}

/-- Punctured-polydisc cohomology input. -/
def Calculation : Prop :=
  ∀ {I : Type} [Fintype I] [LinearOrder I] {S : Finset I}
    {X : Type} [TopologicalSpace X] [Plots X] {U : Opens X} {t : I → Form X U}
    {ι : Type} [Fintype ι] {f : S → ι} {a : ι → ℂ} {r : ℝ}
    (e : Chart X (ι → ℂ)),
    Injective f → (∀ i, a (f i) = 0) → 0 < r →
    e.source = U → e.target = region f a r →
    (∀ i : S, IsDlog (t i) (fun x => e x (f i))) →
    ∀ m, Basis S t m

variable {α : Form X U} {z : X → ℂ}

lemma IsDlog.closed (h : IsDlog α z) : d α = 0 := by
  obtain ⟨_,_,rfl⟩ := h; exact d_dlog ..

lemma IsDlog.hasDeg (h : IsDlog α z) : α.HasDeg 1 := by
  obtain ⟨_,_,rfl⟩ := h; exact hasDeg_dlog ..

lemma IsDlog.congr (h : IsDlog α z) {z' : X → ℂ} (e : Set.EqOn z z' U) :
    IsDlog α z' := by
  obtain ⟨hz,hn,rfl⟩ := h
  have hz' : SmoothOn z' U :=
    fun _ hx => (hz hx).congr ((U.2.eventually_mem hx).mono fun _ hy => e hy)
  refine ⟨hz',fun x hx => by rw [← e hx]; exact hn x hx,?_⟩
  have e' : ofFun z hz = ofFun z' hz' := ofFun_inj.mpr e
  rw [dlog_eq_iff,e',mul_dlog]

lemma IsDlog.restr (h : IsDlog α z) {V : Opens X} (le : V ≤ U) :
    IsDlog (Form.restr le α) z := by
  obtain ⟨hz,hn,rfl⟩ := h
  exact ⟨hz.mono le,fun x hx => hn x (le hx),pull_dlog (g := id) (mg := le) hz hn⟩

variable [LinearOrder I] {M N : Type*} [Monoid M] [Monoid N]

lemma wedge_congr {t t' : I → M} {s : Finset I} (h : ∀ i ∈ s, t i = t' i) :
    wedge t s = wedge t' s :=
  congrArg List.prod (List.map_congr_left fun i hi => h i ((Finset.mem_sort _).mp hi))

lemma map_wedge {F : Type*} [FunLike F M N] [MonoidHomClass F M N]
    (φ : F) (t : I → M) (s : Finset I) :
    φ (wedge t s) = wedge (fun i => φ (t i)) s := by
  rw [wedge,wedge,map_list_prod,List.map_map]
  rfl

variable {S : Finset I} {m : ℤ}

lemma powers_induction (t : I → M) (s : Powers S m) (P : ℤ → M → Prop)
    (h1 : P 0 1) (hm : ∀ i ∈ S, ∀ j y, P j y → P (1+j) (t i * y)) :
    P m (wedge t s) := by
  have aux (l : List I) (hl : ∀ i ∈ l, i ∈ S) : P l.length (l.map t).prod := by
    induction l with
    | nil => simpa using h1
    | cons i l ih =>
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm,List.map_cons,List.prod_cons]
      exact hm i (hl i (by simp)) _ _ (ih fun _ h => hl _ (List.mem_cons_of_mem _ h))
  have := aux (s.val.sort (· ≤ ·)) (fun _ hi => s.property.1 ((Finset.mem_sort _).mp hi))
  rwa [Finset.length_sort,s.property.2] at this

variable {t : I → Form X U}

lemma wedge_degree (ht : ∀ i ∈ S, (t i).HasDeg 1) (s : Powers S m) :
    (wedge t s).HasDeg m :=
  powers_induction t s (fun i a => a.HasDeg i) hasDeg_one
    (fun i hi _ _ => (ht i hi).mul)

lemma wedge_closed (ht : ∀ i ∈ S, d (t i) = 0) (s : Powers S m) :
    d (wedge t s) = 0 :=
  powers_induction t s (fun _ a => d a = 0) d_one
    (fun i hi _ _ h => by rw [d_mul,ht i hi,h,zero_mul,mul_zero,add_zero])

lemma gen_restr {V : Opens X} (ht : ∀ i ∈ S, d (t i) = 0)
    (le : V ≤ U) (s : Powers S m) :
    (restrCx le).H m (gen t s) = gen (fun i => restr le (t i)) s := by
  rw [gen,restrCx_cls le m (wedge_closed ht s),map_wedge,gen]

end OAI.NumberTheory.Transcendence.Analytic.Punctured
