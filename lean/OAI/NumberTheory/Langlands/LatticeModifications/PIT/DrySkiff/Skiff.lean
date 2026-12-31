module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Packet cuts respect push, wr, join
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

variable {B : Bench} {p q : Lamp B}

structure DrySkiff (R : ∀ X, p.Cut X → q.Cut X → Prop) : Prop where
  push {X Y u v} (f : B.Arr X Y) : R X u v →
    R Y ((p.eye.map f).push u) ((q.eye.map f).push v)
  wr {X u v} (E : B.N) : R X u v →
    R (X ⊗ₒ E) (p.wr u E) (q.wr v E)
  join {X} {ι : Type} (s : Finset ι) {u v} :
    (∀ i, R X (u i) (v i)) → R X (s.sup u) (s.sup v)


/-- Changing depth and factor. -/
lemma DrySkiff.withParams {R : ∀ X, p.Cut X → q.Cut X → Prop} (h : DrySkiff R)
    (τ) (s : ℝ) (a : 0 < s) (σ) (r : ℝ) (b : 0 < r) :
    DrySkiff (p := ⟨p.H,p.eye,τ,s,a⟩) (q := ⟨q.H,q.eye,σ,r,b⟩) R :=
  ⟨h.push,h.wr,h.join⟩

lemma DrySkiff.map {R : ∀ X, p.Cut X → q.Cut X → Prop} (h : DrySkiff R) {X Y : B.N} {u v}
    (f : Mor X Y) : R X u v → R Y ((p.eval.map f).push u) ((q.eval.map f).push v) :=
  h.push (B.F.map f)

variable {I : Type} {M : Machine I} {i : I} {p q : Lamps M}
variable {P : Plate p} {Q : Plate q}

lemma DrySkiff.packet {R : ∀ X, (p i).Cut X → (q i).Cut X → Prop} (h : DrySkiff R)
    (d : ∀ A, R _ (P.cut i A) (Q.cut i A)) (x) (u) :
    R _ (P.packet i x u) (Q.packet i x u) :=
  h.join _ fun j => h.map _ (h.map _ (h.wr _ (h.push _ (d (u j).root))))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
