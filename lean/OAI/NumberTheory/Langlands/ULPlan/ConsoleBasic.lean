module

public import OAI.NumberTheory.Langlands.ULPlan.Console
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Console calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

theorem unitConsole_sends (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (P.unitConsole X).Sends (P.unitConsole Y) f (P.map X Y f) :=
  ⟨P.raw X Y f, P.q.carries_map _, fun i => (P.eval i).carries_map _⟩

namespace Console

variable {P} {X Y Z : P.cat} {x y z : ∀ i, C i} (a : P.Console X x) (b : P.Console Y y)

theorem sends_aid : a.Sends a (fun i => aid (x i)) (aid X) :=
  ⟨_, P.q.carries_aid a.peak, fun i => (P.eval i).carries_aid (a.side i)⟩

theorem sends_zero : a.Sends b 0 0 :=
  ⟨_, P.q.carries_zero a.peak b.peak, fun i => (P.eval i).carries_zero _ _⟩

@[simp] theorem eval_rawTake (p : ∀ i, Sb (x i)) (i : I) :
    (P.eval i).subVia (a.side i) (a.rawTake p) = p i := by
  rw [AF.subVia, rawTake, P.eval_seqSub]
  exact (a.side i).sub.apply_symm_apply _

theorem take_eq (p : ∀ i, Sb (x i)) (S : Sb a.A)
    (h : ∀ i, (P.eval i).subVia (a.side i) S = p i) :
    a.take p = P.q.subVia a.peak S := by
  replace h (i) : (a.side i).sub.symm (p i) = (P.eval i).sub S :=
    ((a.side i).sub.symm_apply_eq).mpr (h i).symm
  rw [take, rawTake]
  rw [funext h, P.seqSub_eval]

@[simp] theorem take_top : a.take (fun _ => ⊤) = ⊤ :=
  (a.take_eq _ ⊤ (by simp)).trans (by simp)

@[simp] theorem take_bot : a.take (fun _ => ⊥) = ⊥ :=
  (a.take_eq _ ⊥ (by simp)).trans (by simp)

theorem take_inf (p q : ∀ i, Sb (x i)) :
    a.take (fun i => p i ⊓ q i) = a.take p ⊓ a.take q := by
  refine (a.take_eq _ (a.rawTake p ⊓ a.rawTake q) ?_).trans (P.q_exact.subVia_inf _ _ _)
  intro i
  rw [(P.eval_exact i).subVia_inf, eval_rawTake, eval_rawTake]

theorem take_sup (p q : ∀ i, Sb (x i)) :
    a.take (fun i => p i ⊔ q i) = a.take p ⊔ a.take q := by
  refine (a.take_eq _ (a.rawTake p ⊔ a.rawTake q) ?_).trans (P.q_exact.subVia_sup _ _ _)
  intro i
  rw [(P.eval_exact i).subVia_sup, eval_rawTake, eval_rawTake]

/-- Transport an arbitrary raw family of arrows. -/
def takeMor (f : ∀ i, Mor (x i) (y i)) : Mor X Y :=
  a.peak.inv ≫ₐ P.q.map (P.seqMor a.A b.A
    (fun i => (a.side i).hom ≫ₐ f i ≫ₐ (b.side i).inv)) ≫ₐ b.peak.hom

theorem sends_takeMor (f : ∀ i, Mor (x i) (y i)) :
    a.Sends b f (a.takeMor b f) := by
  refine ⟨_, P.q.carries _ _ _, fun i => ?_⟩
  simp [AF.Carries]

variable {a b} {c : P.Console Z z}
  {f f' : ∀ i, Mor (x i) (y i)} {g : ∀ i, Mor (y i) (z i)}
  {F F' : Mor X Y} {G : Mor Y Z}

namespace Sends

theorem seq (h : a.Sends b f F) (k : b.Sends c g G) :
    a.Sends c (fun i => f i ≫ₐ g i) (F ≫ₐ G) := by
  obtain ⟨_, h, ih⟩ := h
  obtain ⟨_, k, ik⟩ := k
  exact ⟨_, h.seq k, fun i => (ih i).seq (ik i)⟩

theorem add (h : a.Sends b f F) (k : a.Sends b f' F') :
    a.Sends b (f + f') (F + F') := by
  obtain ⟨_, h, ih⟩ := h
  obtain ⟨_, k, ik⟩ := k
  exact ⟨_, h.add k, fun i => (ih i).add (ik i)⟩

theorem neg (h : a.Sends b f F) : a.Sends b (-f) (-F) := by
  obtain ⟨_, h, ih⟩ := h
  exact ⟨_, h.neg, fun i => (ih i).neg⟩

theorem eq (h : a.Sends b f F) : F = a.takeMor b f := by
  obtain ⟨d, h, ih⟩ := h
  rw [takeMor, h.eq]
  have (i : I) : (a.side i).hom ≫ₐ f i ≫ₐ (b.side i).inv = (P.eval i).map d := by
    rw [(ih i).inv_comm, IsoA.hom_inv_seq]
  rw [funext this, P.seqMor_eval]

theorem unique (h : a.Sends b f F) (k : a.Sends b f F') : F = F' :=
  h.eq.trans k.eq.symm

theorem push (h : a.Sends b f F) (p : ∀ i, Sb (x i)) :
    b.take (fun i => (f i).push (p i)) = F.push (a.take p) := by
  obtain ⟨d, h, ih⟩ := h
  refine (b.take_eq _ (d.push (a.rawTake p)) ?_).trans (h.subVia_push P.q_exact _)
  intro i
  rw [(ih i).subVia_push (P.eval_exact i), eval_rawTake]

theorem range (h : a.Sends b f F) :
    b.take (fun i => (f i).range) = F.range := by
  simpa using h.push (fun _ => ⊤)

theorem pull (h : a.Sends b f F) (p : ∀ i, Sb (y i)) :
    a.take (fun i => (f i).pull (p i)) = F.pull (b.take p) := by
  obtain ⟨d, h, ih⟩ := h
  refine (a.take_eq _ (d.pull (b.rawTake p)) ?_).trans (h.subVia_pull P.q_exact _)
  intro i
  rw [(ih i).subVia_pull (P.eval_exact i), eval_rawTake]

theorem ker (h : a.Sends b f F) :
    a.take (fun i => (f i).ker) = F.ker := by
  simpa using h.pull (fun _ => ⊥)

end Sends
end Console

@[simp] theorem unitConsole_take (X : P.cat) (p : ∀ i, Sb (X.rep i)) :
    (P.unitConsole X).take p = P.sub X p := by
  refine ((P.unitConsole X).take_eq p (P.rawSub X p) ?_).trans (P.q.subVia_refl _)
  intro i
  exact ((P.eval i).subVia_refl _).trans (P.eval_rawSub ..)

end OAI.NumberTheory.Langlands.ULPlan
