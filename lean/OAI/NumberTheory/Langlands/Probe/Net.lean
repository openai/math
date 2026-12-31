module

public import OAI.NumberTheory.Langlands.Probe.Front

/-!
# Framing independent slots

P4. Each edge uses a probe operation. Assume the evaluations commute
up to isomorphism on objects for every square.

No coherence of diagrams or evaluations is needed for pricing.
We choose arbitrary paths (order of framing) to define the price and
the linear action on additive measurements. Both are independent of
this choice when used on their domains (upper half-planes,
respectively additive measurements).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open Price DG

variable {α : Type}

/-- Add the lane i to s, resulting in t. -/
structure Step (s : Finset α) (i : α) (t : Finset α) : Prop where
  notMem : i ∉ s
  mem (j : α) : j ∈ t ↔ j = i ∨ j ∈ s

namespace Step

variable {s t u : Finset α} {i j : α}

lemma subset (p : Step s i t) : s ⊆ t := fun _ h => (p.mem _).mpr (.inr h)

lemma here (p : Step s i t) : i ∈ t := (p.mem _).mpr (.inl rfl)

lemma lt (p : Step s i t) : s.card < t.card :=
  Finset.card_lt_card ⟨p.subset, fun h => p.notMem (h p.here)⟩

lemma before (p : Step s i t) (k : α) : k ∈ s ↔ k ∈ t ∧ k ≠ i := by
  rw [p.mem]
  by_cases e : k = i
  · simp [e,p.notMem]
  · simp [e]

lemma unique (p : Step s i t) (q : Step u i t) : s = u := by
  ext k; rw [p.before, q.before]

lemma erase [DecidableEq α] (h : i ∈ t) : Step (t.erase i) i t where
  notMem := Finset.notMem_erase _ _
  mem j := by
    by_cases e : j = i
    · simp [e,h]
    · simp [e]

lemma exists_of_mem (h : i ∈ t) : ∃ s, Step s i t := by
  classical
  exact ⟨_,erase h⟩

lemma exists_of_ne (h : t ≠ ∅) : ∃ i s, Step s i t := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
  exact ⟨i,exists_of_mem hi⟩

lemma square (p : Step s i t) (q : Step u j t) (h : i ≠ j) :
    ∃ v, Step v i u ∧ Step v j s := by
  obtain ⟨v,r⟩ := exists_of_mem ((q.before _).mpr ⟨p.here,h⟩)
  obtain ⟨w,k⟩ := exists_of_mem ((p.before _).mpr ⟨q.here,h.symm⟩)
  have e : v = w := by
    ext x; rw [r.before,q.before,k.before,p.before]; tauto
  exact ⟨_, r, e.symm ▸ k⟩

lemma induction {P : Finset α → Prop} (empty : P ∅)
    (edge : ∀ ⦃s i t⦄, Step s i t → P s → P t) (s : Finset α) : P s := by
  by_cases e : s = ∅
  · exact e.symm ▸ empty
  obtain ⟨_,t,p⟩ := exists_of_ne e
  have := p.lt
  exact edge p (induction empty edge t)
termination_by s.card

end Step

namespace Fold

variable {X : Finset α → Type*} (x : X ∅)
  (f : ∀ ⦃s i t⦄, Step s i t → X s → X t)

open Classical in
def run (t : Finset α) : X t :=
  if h : t = ∅ then h.symm ▸ x
  else
    let p := (Step.exists_of_ne h).choose_spec.choose_spec
    have := p.lt
    f p (run _)
termination_by t.card

lemma empty : run x f ∅ = x := by rw [run]; simp

lemma step {t : Finset α} (h : t ≠ ∅) :
    ∃ i s, ∃ p : Step s i t, run x f t = f p (run x f s) := by
  refine ⟨_,_,(Step.exists_of_ne h).choose_spec.choose_spec,?_⟩
  rw [run, dite_eq_right h]

end Fold

structure Net (L : α → Dial) (C : Finset α → DGCat.{0}) [∀ s, Stable (C s)] where
  edge {s t i} (p : Step s i t) : Card (L i) (C s) (C t)
  swap {v s u t i j}
    (p : Step v i s) (q : Step s j t) (r : Step u i t) (k : Step v j u) :
    (edge p).Swap (edge q) (edge r) (edge k)

namespace Net

variable {L : α → Dial} {C : Finset α → DGCat.{0}} [∀ s, Stable (C s)]
  (n : Net L C) (P : Val (C ∅))

def price (s : Finset α) (z : α → ℂ) : Val (C s) :=
  Fold.run (X := fun s => Val (C s)) P (fun _ i _ p Q => (n.edge p).run Q (z i)) s

abbrev Labels (A : DGCat.{0}) [Stable A] := A.triCat → ℂ

def lin (s : Finset α) (z : α → ℂ) : Labels (C ∅) →ₗ[ℂ] Labels (C s) :=
  Fold.run (X := fun s => Labels (C ∅) →ₗ[ℂ] Labels (C s)) LinearMap.id
    (fun _ i _ p M => ((n.edge p).lin (z i)).comp M) s

lemma price_empty (z : α → ℂ) : n.price P ∅ z = P := Fold.empty ..

lemma lin_empty (z : α → ℂ) : n.lin ∅ z = LinearMap.id := Fold.empty ..

variable [FrontAPI] {z : α → ℂ} {s t : Finset α} {i : α}

/-- Frame vectors valid on the slots s. -/
@[expose] def domain (s : Finset α) : Set (α → ℂ) :=
  {z | ∀ i ∈ s, z i ∈ uhp}

omit [FrontAPI] in
lemma domain_mono (h : s ⊆ t) : domain t ⊆ domain s :=
  fun _ hz i m => hz i (h m)

lemma price_edge (p : Step s i t) (hz : z ∈ domain t) :
    n.price P t z = (n.edge p).run (n.price P s z) (z i) := by
  induction t using WellFounded.induction (measure Finset.card).wf generalizing s i with
  | _ t ih =>
    obtain ⟨j,u,q,d⟩ : ∃ j u, ∃ q : Step u j t,
        n.price P t z = (n.edge q).run (n.price P u z) (z j) :=
      Fold.step _ _ (Finset.nonempty_iff_ne_empty.mp ⟨_,p.here⟩)
    by_cases e : i = j
    · subst j
      obtain rfl := p.unique q
      exact d
    obtain ⟨_,r,k⟩ := p.square q e
    rw [d, ih u q.lt r (domain_mono q.subset hz), ih s p.lt k (domain_mono p.subset hz)]
    exact law.swap (n.swap r q p k) _ (hz _ p.here) (hz _ q.here)

omit [FrontAPI] in
private lemma lin_step (h : t ≠ ∅) (W : Labels (C ∅)) (z : α → ℂ) :
    ∃ j u, ∃ q : Step u j t,
      n.lin t z W = (n.edge q).lin (z j) (n.lin u z W) := by
  obtain ⟨_,_,q,e⟩ : ∃ j u, ∃ q : Step u j t,
      n.lin t z = ((n.edge q).lin (z j)).comp (n.lin u z) :=
    Fold.step _ _ h
  exact ⟨_,_,q, by rw [e]; rfl⟩

lemma isCharge {W} (h : IsCharge W) (t) (z) : IsCharge (n.lin t z W) := by
  induction t using WellFounded.induction (measure Finset.card).wf with
  | _ t ih =>
    by_cases e : t = ∅
    · subst t; rw [lin_empty]; exact h
    obtain ⟨_,_,q,d⟩ := n.lin_step e W z
    rw [d]
    exact (law.spec _).isCharge (ih _ q.lt) _

lemma lin_edge (p : Step s i t) {W} (h : IsCharge W) (z : α → ℂ) :
    n.lin t z W = (n.edge p).lin (z i) (n.lin s z W) := by
  induction t using WellFounded.induction (measure Finset.card).wf generalizing s i with
  | _ t ih =>
    obtain ⟨j,u,q,d⟩ := n.lin_step (Finset.nonempty_iff_ne_empty.mp ⟨_,p.here⟩) W z
    by_cases e : i = j
    · subst j
      obtain rfl := p.unique q
      exact d
    obtain ⟨_,r,k⟩ := p.square q e
    rw [d, ih u q.lt r, ih s p.lt k]
    exact law.swapLin (n.swap r q p k) (n.isCharge h ..) ..

lemma charge (hz : z ∈ domain s) :
    (n.price P s z).1.Z = n.lin s z P.1.Z := by
  induction s using Step.induction with
  | empty => rw [price_empty, lin_empty]; rfl
  | edge p ih =>
    rw [n.price_edge _ p hz, n.lin_edge p (@P.1.add),
      ← ih (domain_mono p.subset hz)]
    exact (law.spec _).charge _ (hz _ p.here)

lemma contract {W} (h : IsCharge W) {k : ℝ} (hk : 0 ≤ k)
    (b : ∀ X, ‖W X‖ ≤ k * P.1.mass X) (hz : z ∈ domain s) :
    ∀ X, ‖n.lin s z W X‖ ≤ k * (n.price P s z).1.mass X := by
  induction s using Step.induction with
  | empty => rw [price_empty, lin_empty]; exact b
  | edge p ih =>
    rw [n.lin_edge p h, n.price_edge _ p hz]
    exact (law.spec _).contract _ (n.isCharge h ..) hk
      (ih (domain_mono p.subset hz)) (hz _ p.here)

open scoped ComplexConjugate

lemma bar {W} (h : IsCharge W) (s) (z : α → ℂ) :
    n.lin s (fun i => conj (z i)) (fun Y => conj (W Y)) =
      fun X => conj (n.lin s z W X) := by
  have hb : IsCharge (fun Y => conj (W Y)) := fun _ _ _ e =>
    (congrArg conj (h e)).trans (map_add _ _ _)
  induction s using Step.induction with
  | empty => rw [lin_empty, lin_empty]; rfl
  | edge p ih =>
    rw [n.lin_edge p hb, n.lin_edge p h, ih]
    exact funext ((law.spec _).bar _ _)

lemma price_congr {z' : α → ℂ} (hz : z ∈ domain s) (eq : ∀ i ∈ s, z i = z' i) :
    n.price P s z = n.price P s z' := by
  induction s using Step.induction with
  | empty => rw [price_empty, price_empty]
  | edge p ih =>
    rw [n.price_edge _ p hz, n.price_edge _ p (fun i m => by rw [← eq i m]; exact hz i m),
      eq _ p.here, ih (domain_mono p.subset hz) (fun i m => eq i (p.subset m))]

lemma lin_congr {W} (h : IsCharge W) {z' : α → ℂ} (eq : ∀ i ∈ s, z i = z' i) :
    n.lin s z W = n.lin s z' W := by
  induction s using Step.induction with
  | empty => rw [lin_empty, lin_empty]
  | edge p ih =>
    rw [n.lin_edge p h, n.lin_edge p h, eq _ p.here, ih (fun i m => eq i (p.subset m))]

lemma price_cont (s) : ContinuousOn (fun z => (n.price P s z).1) (domain s) := by
  refine Continuous.comp_continuousOn continuous_subtype_val ?_
  induction s using Step.induction with
  | empty => exact continuousOn_const.congr (fun _ _ => n.price_empty P _)
  | @edge s i t p ih =>
    refine ((law.spec (n.edge p)).cont.comp
      ((ih.mono (domain_mono p.subset)).prodMk (continuous_apply i).continuousOn)
      (fun z hz => hz i p.here)).congr (fun z hz => n.price_edge _ p hz)

lemma lin_cont' {W} (h : IsCharge W) (s) :
    ∀ g : Labels (C s) →ₗ[ℂ] ℂ, Continuous (fun z => g (n.lin s z W)) := by
  induction s using Step.induction with
  | empty => simp [lin_empty, continuous_const]
  | @edge s i t p ih =>
    intro g
    let g' w := g.comp ((n.edge p).lin w)
    refine ((ih (g' 0)).add ((continuous_apply i).mul
      ((ih (g' 1)).sub (ih (g' 0))))).congr ?_
    intro z
    let f w := (n.edge p).lin w (n.lin s z W)
    rw [n.lin_edge p h]
    have e : f (z i) = f 0 + z i • (f 1 - f 0) :=
      funext ((law.spec _).affine _ _)
    change g (f 0) + _ = g (f (z i))
    rw [e, map_add, map_smul, map_sub]
    rfl

lemma lin_cont {W} (h : IsCharge W) (s) (X) : Continuous (fun z => n.lin s z W X) :=
  n.lin_cont' h s (LinearMap.proj X)

lemma affine [DecidableEq α] {W} (h : IsCharge W) (z : α → ℂ) (hi : i ∈ s) (w : ℂ) (X) :
    n.lin s (Function.update z i w) W X =
      n.lin s (Function.update z i 0) W X +
        w * (n.lin s (Function.update z i 1) W X - n.lin s (Function.update z i 0) W X) := by
  obtain ⟨t,p⟩ := Step.exists_of_mem hi
  have e (a) : n.lin t (Function.update z i a) W = n.lin t z W :=
    n.lin_congr h (fun j hj => Function.update_of_ne ((p.before j).mp hj).2 _ _)
  simp only [n.lin_edge p h, Function.update_self, e]
  exact (law.spec _).affine _ _ _

end Net
end OAI.NumberTheory.Langlands.Probe
