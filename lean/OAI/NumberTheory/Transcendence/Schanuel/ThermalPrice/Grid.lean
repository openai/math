module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Crossings

/-!
## Weaving moves on a cube
Grid trick as in PeriodRelations.ModularFlow Tile.step. A separate axis per reading,
two axes per pair; edges indexed by the enlarged cube. Dummy
partners at boundary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open Crossing

variable {L L' : Layout Plane X}

namespace GridMoves
variable {n : ℕ}

/-- Parallel array with translations. -/
abbrev spread (z : Y → Plane) (L : Layout Plane X) :=
  Layout.pi (fun y => L.map (z y + ·))

def step (i : I) (y : I → Fin n) (j : I) :=
  if j = i then (y j).succ else (y j).castSucc

lemma step_inj (i : I) : Function.Injective (step (n := n) i) := by
  intro x y e
  funext j
  have h := congrFun e j
  by_cases hj : j = i <;> simpa [step,hj] using h

def loc [Fintype I] (a : I → Plane) (y : I → Fin n) := ∑ i, (y i).val • a i

lemma slide [Fintype I] (a : I → Plane) (y : I → Fin n) (i) :
    loc a (step i y) = loc a y + a i := by
  unfold loc
  calc
    _ = ∑ j, ((y j).val • a j + if j = i then a i else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i <;> simp [step,h,add_smul]
    _ = _ := by simp [Finset.sum_add_distrib]

def post (i : I) (f : X → Bool) : (I → Fin (n+1)) → ((I → Fin n) → X) → Bool :=
  Function.extend (step i) (fun y x => f (x y)) (fun _ _ => false)

lemma post_step (i : I) (f : X → Bool) (y : I → Fin n) x :
    post i f (step i y) x = f (x y) := by
  rw [post,(step_inj i).extend_apply]

lemma posted [Fintype I] {f : X → Bool} {p}
    (h : L.At p f) {a : I → Plane} {i : I} {r : (I → Fin (n+1)) → Plane}
    (site : ∀ y, r (step i y) = loc a y + p) y :
    (spread (loc a) L).At (r y) (post i f y) := by
  by_cases hy : y ∈ Set.range (step i)
  · obtain ⟨z,rfl⟩ := hy
    intro x x' e
    rw [post_step,post_step]
    exact h _ _ (e z p (site z).symm)
  · rw [post,Function.extend_apply' _ _ y hy]
    exact fun _ _ _ => rfl

lemma size (I : Type) [Fintype I] {a b : ℝ} (h : a < b) :
    ∃ n : ℕ, 0 < n ∧ (Fintype.card (I → Fin n) : ℝ)*a ≤
      Fintype.card (I → Fin (n+1))*b := by
  have t := ((tendsto_natCast_div_add_atTop (1:ℝ)).pow (Fintype.card I)).mul_const a
  rw [one_pow,one_mul] at t
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds h))).exists
  simp only [div_pow,div_mul_eq_mul_div] at he
  exact ⟨n,hn,by simpa using ((div_lt_iff₀' (by positivity)).mp he).le⟩

lemma weave {r δ : ℝ} (h : Move t L L' r) (hd : δ < r) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (z : Y → Plane),
    ∃ (I : Type) (_ : Fintype I) (D : Braid (spread z L) (spread z L') I),
      Fintype.card Y * δ ≤ ∑ i, reward t (D.gap i) := by
  obtain ⟨J,fj,d,a,b,A,B,at_ab,exit_hr,rwrd⟩ := h
  let dir := Sum.elim a (fun j => b j - d j)
  obtain ⟨n,hn,weight⟩ := size (J ⊕ J) (hd.trans_le rwrd)
  let : NeZero n := ⟨hn.ne'⟩
  let Y := J ⊕ J → Fin n
  let z : Y → Plane := loc dir
  let W := J ⊕ J → Fin (n+1)
  let p : W → Plane := loc dir
  let q i w := p w + d i
  have ps i (y : Y) : p (step (.inl i) y) = z y + a i := slide dir y _
  have qs i (y : Y) : q i (step (.inr i) y) = z y + b i := by
    simp [q,p,z,dir,slide,add_assoc]
  let D : Braid (spread z L) (spread z L') (W × J) := {
    p := fun e => p e.1
    q := fun e => q e.2 e.1
    pos := fun e => by simpa [q] using (at_ab e.2).1
    read := fun e x => (post (Sum.inl e.2) (A e.2) e.1 x, post (Sum.inr e.2) (B e.2) e.1 x)
    loc := fun e =>
      (posted (at_ab e.2).2.1 (ps e.2) e.1).local_atom.prod
        (posted (at_ab e.2).2.2 (qs e.2) e.1).local_atom
    exit := by
      intro s x x' hr ha hb y s' es
      subst s
      refine exit_hr s' _ _ (hr y s' rfl) ?_ ?_
      · rintro i rfl
        have e : q i (step (.inl i) y) = _ :=
          (congrArg (· + d i) (ps i y)).trans (add_assoc _ _ _)
        simpa only [post_step] using ha (step (.inl i) y,i) e
      · rintro i rfl
        have e : p (step (.inr i) y) = z y + (b i - d i) := slide dir y _
        simpa only [post_step] using hb (step (.inr i) y,i) e }
  refine ⟨Y,inferInstance,inferInstance,z,W × J,inferInstance,D,?_⟩
  have gaps w i : D.gap (w,i) = ‖d i‖ := by simp [Braid.gap,D,q]
  rw [Fintype.sum_prod_type]
  simp_rw [gaps,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simpa only [← Nat.card_eq_fintype_card] using weight

end GridMoves
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
