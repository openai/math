module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Unary

/-!
# Truncating stacks

Signals respect truncation strictly, thanks to fronts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

lemma trunc_cap (hf : Cap A l f) (h : k ≤ l) : Cap A k f :=
  hf.mono le_rfl (mul_le_mul_of_nonneg_left (stackBudget_anti p h) (Nat.cast_nonneg _))

lemma one_cap : Cap A 1 f ↔ OFit .base A.s f := by
  simp [Cap,OFit,purse,stackBudget_one,depthBudget]

lemma trunc_lead (h : k ≤ l) (i : Fin k) (x : Stack p l A.s) (a) :
    Lead i (Stack.trunc h x) a ↔ Lead (i.castLE h) x a := by
  rw [Lead,Stack.trunc_trunc]; rfl

lemma trunc_lift {P : Plate B A l} {Q : Plate B A k} (h : k ≤ l)
    (s : Sends P Q (Stack.trunc h))
    (eq : ∀ i : Fin k, front Q i = front P (i.castLE h))
    {m : Model B} {y} (hy : m.Read Q y) :
    ∃ x, m.Read P x ∧ y = fun j => Stack.trunc h (x j) := by
  obtain ⟨T,u⟩ := push_down P (pile p k A.s)
    (Stack.trunc h).toAddMonoidHom (Stack.trunc_surj h)
  suffices Q = T by
    rw [this] at hy
    exact (u ..).mp hy
  refine em_eq_of_rk (le_by ?_) ?_
  · intro n _ t
    obtain ⟨_,a,rfl⟩ := (u ..).mp t
    exact s n a
  rw [← sum_front,← sum_front Q]
  refine Finset.sum_le_sum fun i _ => rk_strictMono.monotone ?_
  rw [eq]
  refine le_by fun n _ a => ?_
  obtain ⟨_,t,a⟩ := read_front.mp a
  exact read_front.mpr ⟨_,(u ..).mpr ⟨_,t,rfl⟩,fun j => (trunc_lead h ..).mpr (a j)⟩

lemma head_inj {X : Type} [CommRing X] :
    Function.Injective (Stack.head Nat.zero_lt_one (p := p) (R := X)) := by
  intro x y e
  ext i
  rw [Subsingleton.elim i ⟨0,Nat.zero_lt_one⟩]
  simpa [Stack.head_eq] using e

abbrev top {X : Type} [CommRing X] : Stack p 1 X →+* X := Stack.head Nat.zero_lt_one

lemma read_one {P : Plate B A 1} {m : Model B} {x} :
    m.Read P x ↔ m.Read (front P 0) (fun j => top (x j)) := by
  have e y z : Lead (0 : Fin 1) y (top (z : Stack p 1 A.s)) ↔ y = z := by
    rw [lead_iff, and_iff_right (by simp)]
    simpa [top,Stack.head_eq] using head_inj.eq_iff (a := y) (b := z)
  simp [read_front,e,← funext_iff]

namespace Hub
variable (H)

lemma trunc_natural (h : k ≤ l) (A : Node p) (R) :
    H.Natural A R (Stack.trunc h).toAddMonoidHom := by
  refine ⟨fun _ _ => ?_,fun _ v m x hx => v.read.mpr fun i => ?_⟩
  · simp [biller,times]
  · change m.Read (A := labOf A.s) _ (fun j => (Stack.trunc h (x j)).coeff i)
    simp only [Stack.coeff_trunc]
    exact v.read.mp hx (i.castLE h)

variable [EmMetricTheorem]

lemma truncate (hf : Cap A l f) (h : k ≤ l) :
    Sends (H.display A l f) (H.display A k f) (Stack.trunc h) := by
  obtain ⟨u,a,b,-⟩ := approx hf
  have c i : ProperTent A k (u i) := ⟨(b i).tent,trunc_cap (b i).cap h⟩
  refine sends_limit (Stack.trunc h).toAddMonoidHom (H.display_limit a b)
    (H.display_limit a c) fun i => H.descends (b i) (c i) (Stack.trunc h) fun _ hr => ?_
  filter_upwards [H.tape_natural l k hr (b i).tent] with D t e
  exact ⟨Stack.trunc h,t _ (H.trunc_natural h _ _),fun _ _ k j => by
    rw [Stack.coeff_trunc,Stack.coeff_trunc]; exact k _⟩

lemma lift (hf : Cap A l f) (h : k ≤ l)
    {m : Model B} {y} (hy : m.Read (H.display A k f) y) :
    ∃ x, m.Read (H.display A l f) x ∧ y = fun j => Stack.trunc h (x j) :=
  trunc_lift h (H.truncate hf h)
    (fun i => ((H.profile (trunc_cap hf h)).grade _).trans ((H.profile hf).grade (i.castLE h)).symm) hy

lemma read_top (hf : Cap A 1 f) {m : Model B} {x} :
    m.Read (H.display A 1 f) x ↔ m.Read (H.q A f) (fun j => top (x j)) := by
  rw [read_one,(H.profile hf).grade]
  simp [scene,spread,fee]

lemma pull_top (hf : Cap A 1 f) :
    Pulls (H.display A 1 f) (H.q A f) top.toAddMonoidHom :=
  pulls_iff.mpr (eq_by fun _ _ => Iff.trans (iff_def.mpr
    ⟨fun h => ⟨h.mono (H.profile hf).floor,(H.read_top hf).mp h⟩,
      fun h => (H.read_top hf).mpr h.2⟩) read_pull.symm)

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
