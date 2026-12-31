module

public import OAI.NumberTheory.Langlands.Tensor.Price.HiddenGauge
import OAI.NumberTheory.Langlands.Tensor.Diag
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# Broadcast capacity tests

A family of terminal vectors controlled by one common selector.
A lower bound for their maximum value follows by running the
hidden-site lemma with a broadcast-plus-wires resource.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Classical Finset

variable {X ι K : Type} [Fintype ι] [Field K] (o : X) (x : ι → X)

@[expose] public def star (σ δ : Type) : Format X (σ × (ι → δ)) :=
  (Format.single o).prod (.pi fun i => .single (x i))

@[expose] public def broadcast {σ δ : Type} [Finite σ] [Finite δ]
    (v : ι → σ → δ → K) : Test X K :=
  Test.mk (star o x σ δ) (fun j => ∏ i, v i j.1 (j.2 i))

public theorem relabel_broadcast {σ δ Y : Type} [Finite σ] [Finite δ]
    (v : ι → σ → δ → K) (f : X → Y) :
    Test.relabel f (broadcast o x v) = broadcast (f o) (f ∘ x) v := by
  rw [broadcast,broadcast,Test.relabel_mk]
  congr 1
  ext y
  simp only [star,Format.map_eqAt,Format.prod_eqAt,Format.pi_eqAt,
    Format.single_eqAt,Function.comp_apply]
  constructor
  · exact fun h => ⟨fun e => (h o e.symm).1 rfl,
      fun i e => (h _ e.symm).2 i rfl⟩
  · rintro ⟨a,b⟩ z rfl
    exact ⟨fun e => a (congrArg f e), fun i e => b i (congrArg f e)⟩

@[expose] public def auxSites (ι : Type) [Fintype ι] : Finset (X ⊕ ι) :=
  insert (.inl o) (univ.image Sum.inr)

private def pair (i : ι) : Finset (X ⊕ ι) := {.inl (x i), .inr i}

private def res (σ δ : Type) : Format (X ⊕ ι) (σ × (ι → δ)) :=
  (Format.diag (auxSites o ι) (insert_nonempty _ _)).prod
    (.pi fun i => .diag (pair x i) (insert_nonempty _ _))

private def resource (K σ δ : Type) [Field K] [Finite σ] [Finite δ] : Test (X ⊕ ι) K :=
  Test.mk (res o x σ δ) (fun _ => 1)

variable {σ δ : Type}

private theorem seen : (res o x σ δ).Sees (star o x σ δ) id := by
  intro z a b
  simp [star,res,auxSites,pair]

private theorem right (i : ι) (a b : σ × (ι → δ)) :
    (res o x σ δ).eqAt (.inr i) a b ↔ a.1=b.1 ∧ a.2 i=b.2 i := by
  simp [res,auxSites,pair]

variable [Finite σ] [Finite δ]

private theorem hide {u} (h : u ∈ (resource o x K σ δ).hide) :
    ∃ v : ι → σ → δ → K, broadcast o x v = u := by
  obtain ⟨w,l,rfl⟩ := (Test.mem_hide_mk (seen o x)).mp h
  refine ⟨fun i a b => w i (a,fun _ => b),?_⟩
  rw [broadcast,pushArray_id]
  congr 1
  funext j
  rw [one_mul]
  exact prod_congr rfl fun i _ => l _ _ _ ((right o x i _ _).mpr ⟨rfl,rfl⟩)

set_option backward.isDefEq.respectTransparency.types false in
private theorem resource_pow (m : ℕ) :
    resource o x K σ δ ^ m = resource o x K (Fin m → σ) (Fin m → δ) := by
  let e : (Fin m → σ × (ι → δ)) ≃ ((Fin m → σ) × (ι → Fin m → δ)) :=
    ⟨fun a => (fun j => (a j).1, fun i j => (a j).2 i),
     fun b j => (b.1 j,fun i => b.2 i j), fun _ => rfl,fun _ => rfl⟩
  rw [resource,resource,←Test.mk_pow]
  refine Test.mk_equiv e ?_ ?_
  · intro z a b
    simp only [res,Format.pow,Format.prod_eqAt,Format.pi_eqAt,Format.diag_eqAt]
    constructor
    · exact fun h j => ⟨fun k => congrFun (h.1 k) j,fun i k => congrFun (h.2 i k) j⟩
    · exact fun h => ⟨fun k => funext (fun j => (h j).1 k),
        fun i k => funext fun j => (h j).2 i k⟩
  · simp [tpow,tpi]

set_option backward.isDefEq.respectTransparency.types false in
private theorem price [Nonempty σ] [Nonempty δ]
    {q : Price (X ⊕ ι) K} (hq : q.Law .trivial) :
    q (resource o x K σ δ) =
      ↑(q.width .trivial (auxSites o ι) * Real.log (Nat.card σ) +
        (∑ i, q.gap .trivial (.inl (x i)) (.inr i)) * Real.log (Nat.card δ)) := by
  let A := Format.diag (α:=σ) (auxSites o ι) (insert_nonempty _ _)
  let B (i) := Format.diag (α:=δ) (pair x i) (insert_nonempty _ _)
  let t (_ : σ) := (1:K)
  let u (_ : ι) (_ : δ) := (1:K)
  change q.eval (A.prod (.pi B)) (fun _ => 1) = _
  have e : (fun _ => (1:K)) = (fun j : σ × (ι → δ) => t j.1 * tpi u j.2) := by
    ext; simp [tpi,u,t]
  rw [e,hq.prod,hq.pi]
  simp only [A,B,t,u,hq.diag_one,Tariff.side_trivial,add_zero,sum_mul,
    WithBot.coe_add,Price.gap_def,pair]
  simp

public theorem broadcast_capacity [GaugeAPI] [Nonempty σ] [Nonempty δ]
    {p : Price X K} (hp : p.Law .trivial) {c} (hc : ∀ s, p.width .trivial s ≤ c)
    (r : ℝ) (hr : ∀ q : Price (X ⊕ ι) K, q.Law .trivial →
      (∀ z, q (Test.relabel Sum.inl z) = p z) →
      r < q.width .trivial (auxSites o ι) * Real.log (Nat.card σ) +
        (∑ i, q.gap .trivial (.inl (x i)) (.inr i)) * Real.log (Nat.card δ)) :
    ∃ m : ℕ, 0 < m ∧ ∃ v : ι → (Fin m → σ) → (Fin m → δ) → K,
      ↑((m:ℝ) * r) < p (broadcast o x v) := by
  have : Nonempty X := ⟨o⟩
  have hz : resource o x K σ δ ≠ 0 := by
    intro h
    obtain ⟨i⟩ := (inferInstance : Nonempty (σ × (ι → δ)))
    exact one_ne_zero (congrFun (Test.mk_eq_zero.mp h) i)
  obtain ⟨m,hm,u,hu,h⟩ := hp.capacity hc hz r fun q hq he => by
    rw [price o x hq]
    exact WithBot.coe_lt_coe.mpr (hr q hq he)
  rw [resource_pow] at hu
  obtain ⟨v,rfl⟩ := hide o x hu
  exact ⟨m,hm,v,h⟩

end OAI.NumberTheory.Langlands.Tensor.Branching
