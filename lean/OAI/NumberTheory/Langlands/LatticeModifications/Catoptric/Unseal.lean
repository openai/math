module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.LatticeModifications.Eval
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-!
# Scalar division for multipliers

In one year, when a matrix vanishes in the narrow window, can divide by
depth scalar of wide lamp. Importantly can divide before evaluating the
multiplier (and independently of what other packets we'll put around it).
No control on support of the divided multiplier.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catoptric

open PIT
open scoped Ac

variable {B : Bench} (p : Lamp B) {X Y Z : B.N}

/-- g gives f after scalar. -/
def Unseal (f g : B.Arr X Y) : Prop :=
  p.eye.map g ≫ₐ p.τ.app (p.eval Y) = p.eye.map f

namespace Unseal

lemma exists_of_deep (hp : p.Good) {f : B.Arr X Y}
    (h : (p.eye.map f).range ≤ p.deep _) : ∃ g, Unseal p f g :=
  hp.rich.factor _ _ h

variable {p} {f g : B.Arr X Y}

lemma pre (h : Unseal p f g) (a : B.Arr Z X) :
    Unseal p (a ≫ₐ f) (a ≫ₐ g) := by
  unfold Unseal at *
  rw [Bench.Eye.map_seq, Bench.Eye.map_seq, Mor.seq_assoc, h]

lemma post (h : Unseal p f g) (a : B.Arr Y Z) :
    Unseal p (f ≫ₐ a) (g ≫ₐ a) := by
  unfold Unseal at *
  have e : p.eye.map a ≫ₐ p.τ.app (p.eval Z) = p.τ.app (p.eval Y) ≫ₐ p.eye.map a :=
    p.τ.natural _
  rw [Bench.Eye.map_seq, Bench.Eye.map_seq, Mor.seq_assoc, e, ← Mor.seq_assoc, ← h]

lemma wr (h : Unseal p f g) (hp : p.Good) (Z : B.N) :
    Unseal p (B.A.wr f Z) (B.A.wr g Z) := by
  unfold Unseal at *
  rw [Bench.Eye.map_wr, Bench.Eye.map_wr, hp.wr Y Z, ← Active.wr_seq, h]

lemma wl (h : Unseal p f g) (hp : p.Good) (Z : B.N) :
    Unseal p (B.A.wl Z f) (B.A.wl Z g) :=
  ((h.wr hp _).post _).pre _

lemma zero : Unseal p (0 : B.Arr X Y) 0 := by simp [Unseal]

lemma add {f' g' : B.Arr X Y} (h : Unseal p f g) (h' : Unseal p f' g') :
    Unseal p (f + f') (g + g') := by
  unfold Unseal at *
  rw [Bench.Eye.map_add, Bench.Eye.map_add, Mor.add_seq, h, h']

lemma sum {ι : Type*} {a b : ι → B.Arr X Y} (h : ∀ i, Unseal p (a i) (b i))
    (s : Finset ι) : Unseal p (s.sum a) (s.sum b) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

end Unseal

variable {G : Type} [AddCommGroup G] {R : Graded B.N G}
variable {q r : Pkt B.N G}

/-- Scalar division at entries. -/
def Fault (a b : Mat R B.A q r) : Prop :=
  ∀ i j, Unseal p (a.at i j).arr (b.at i j).arr

namespace Fault

variable {p} {a b : Mat R B.A q r}

lemma exists_of_deep (hp : p.Good)
    (h : ∀ i j, (p.eye.map (a.at i j).arr).range ≤ p.deep _) : ∃ b, Fault p a b := by
  choose g hg using fun i j => Unseal.exists_of_deep p hp (h i j)
  exact ⟨fun i j => Car.mk (g i j), hg⟩

private lemma eval (h : Fault p a b) (hp : p.Good) :
    Unseal p a.eval b.eval := by
  unfold Mat.eval Ent.eval Car.act
  exact Unseal.sum (fun i => Unseal.sum (fun j =>
    ((((h i j).wr hp _).post _).post _).pre _) _) _

private lemma regrade {u v : G} {f g : Car R B.A u X Y}
    (h : Unseal p f.arr g.arr) (e : u = v) :
    Unseal p (f.regrade e).arr (g.regrade e).arr := by
  cases e
  exact h

lemma wr (h : Fault p a b) (hp : p.Good) (z : Pkt B.N G) :
    Fault p (a.wr z) (b.wr z) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  simp only [Mat.at, Mat.wr]
  by_cases e : k = l
  · subst l
    rw [onlyAt_same, onlyAt_same]
    unfold Ent.wr
    apply regrade
    exact ((((h i j).wl hp _).post _).post _).pre _
  · rw [onlyAt_ne _ _ e, onlyAt_ne _ _ e]
    exact Unseal.zero

lemma wl (h : Fault p a b) (hp : p.Good) (z : Pkt B.N G) :
    Fault p (a.wl z) (b.wl z) := by
  rintro ⟨k,i⟩ ⟨l,j⟩
  simp only [Mat.at, Mat.wl]
  by_cases e : k = l
  · subst l
    rw [onlyAt_same, onlyAt_same]
    unfold Ent.wl
    apply regrade
    exact ((h i j).wl hp _).post _
  · rw [onlyAt_ne _ _ e, onlyAt_ne _ _ e]
    exact Unseal.zero

end Fault

open Filter

variable {I : Type} {M : Machine I} {a b : Batch M.N}
variable (U : UFrame I) (v : Viewer M)

/-- Vanishes on entry evaluation mod depth scalar. -/
def Dark (f : MX M a b) : Prop :=
  ∀ᶠ i in U.f, ∀ j k, ((v.lamp i).eye.map ((f.val i (v.mask i)).at j k).arr).range ≤
    (v.lamp i).deep _

/-- Division of raw multiplier at entries, eventually. -/
def Fracture (f g : MX M a b) : Prop :=
  ∀ᶠ i in U.f, Fault (v.lamp i) (f.val i (v.mask i)) (g.val i (v.mask i))

variable {U v} {f g : MX M a b}

lemma Dark.fracture (d : Dark U v f) (good : ∀ i, (v.lamp i).Good) :
    ∃ g, Fracture U v f g := by
  let P (i) (b') := Fault (v.lamp i) (f.val i (v.mask i)) b'
  refine ⟨fun i _ => Classical.epsilon (P i), ?_⟩
  filter_upwards [d] with i h
  exact Classical.epsilon_spec (p := P i) (Fault.exists_of_deep (good i) h)

lemma Fracture.wl (d : Fracture U v f g) (good : ∀ i, (v.lamp i).Good) (c : Batch M.N) :
    Fracture U v (f.wl c) (g.wl c) := by
  filter_upwards [d] with i h using h.wl (good i) (c i)

lemma Fracture.wr (d : Fracture U v f g) (good : ∀ i, (v.lamp i).Good) (c : Batch M.N) :
    Fracture U v (f.wr c) (g.wr c) := by
  filter_upwards [d] with i h using h.wr (good i) (c i)

lemma Fracture.eval (d : Fracture U v f g) (good : ∀ i, (v.lamp i).Good) :
    ∀ᶠ i in U.f, v.map g i ≫ₐ (v.lamp i).τ.app _ = v.map f i := by
  filter_upwards [d] with i h using h.eval (good i)

end OAI.NumberTheory.Langlands.LatticeModifications.Catoptric
