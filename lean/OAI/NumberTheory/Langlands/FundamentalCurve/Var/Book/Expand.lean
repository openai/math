module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stock

/-!
# Expansion

Extend a finite book along a machine embedding. Prescribe new variance and
coupling subject only to split and legality.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

namespace Book
variable {g : Gallery D}

lemma expand (b : Book g ι m) (e : m.Emb n) {p c} (s : D.Stack n p c)
    (k : n.A.pos → ι) {Y H} (hy : M.Above Y p)
    (sy : M.Split k k Y) (sh : M.Split k id H)
    (hy0 : Y.submatrix e.a e.a = b.X) (hh0 : H.submatrix e.a id = b.aim)
    (hp : ∀ i, p (e.a i) = b.p i) (hc : ∀ i, c (e.a i) = b.c i)
    (hk : ∀ i, k (e.a i) = b.pos i) :
    ∃ d : Book g ι n, b.Into d e ∧ d.pos = k ∧ d.p = p ∧ d.c = c ∧
      d.X = Y ∧ d.aim = H := by
  classical
  let v j := (H j (k j), c j)
  let r (x : ι) : {i // b.pos i = x} ↪ {j // k j = x} :=
    ⟨fun i => ⟨e.a i, (hk _).trans i.prop⟩,
      fun _ _ h => Subtype.ext (e.a.injective (congrArg Subtype.val h))⟩
  have hv (i) : v (e.a i) = g.v (b.adr i) := by
    apply Prod.ext _ (hc i)
    change H (e.a i) _ = b.u i
    rw [hk]
    change H.submatrix e.a id i _ = _
    rw [hh0, aim_apply, ite_eq_left rfl]
  choose l old perm val cov using fun x =>
    g.extend (r x) (b.here x) _ (v ∘ Subtype.val) _
      (hy.submatrix Subtype.val_injective) (fun i => hp i) (fun i => hv i) (by
        change M.piece b.pos b.pos (Y.submatrix e.a e.a) x = _
        rw [hy0, local_X])
  let f j := l (k j) ⟨j,rfl⟩
  have hf {j x} (h : k j = x) : f j = l x ⟨j,h⟩ := by subst x; rfl
  let u : n.A.pos ↪ g.Site ι :=
    ⟨fun j => (k j, f j), fun i j h => by
      have h1 := congrArg Prod.fst h
      have h2 : f i = f j := congrArg Prod.snd h
      rw [hf (show k i = k j from h1), hf rfl] at h2
      exact congrArg Subtype.val ((l _).injective h2)⟩
  have lab (j) : g.v (u j).2 = (H j (k j), c j) := val _ _
  have cp : (fun j => g.perm (u j).2) = p := funext fun j => perm _ _
  have cc : (fun j => (g.v (u j).2).2) = c := funext fun j => congrArg Prod.snd (lab j)
  let d : Book g ι n := ⟨u, by rw [cp, cc]; exact s⟩
  refine ⟨d, fun i => Prod.ext (hk i) ?_, rfl, cp, cc, ?_, ?_⟩
  · change f (e.a i) = _
    rw [hf (hk i)]
    exact old _ ⟨i,rfl⟩
  · refine d.split_X.ext sy fun x => ?_
    have el : d.here x = l x := Function.Embedding.ext fun j => hf j.prop
    rw [d.local_X, el]
    exact cov x
  · refine Matrix.ext fun j x => ?_
    rw [aim_apply]
    split
    · next h => subst x; exact congrArg Prod.fst (lab j)
    · next h => exact (sh _ _ h).symm

/-- Add fresh anchors in any positions. No permanent pins there. -/
lemma extend (b : Book g ι m) (k : A.pos → ι)
    {Y : M.Sq (m.A.pos ⊕ A.pos)} {H : M.Rect A.pos ι}
    (hy : D.Legal (m.plus A) Y)
    (sy : M.Split (Sum.elim b.pos k) (Sum.elim b.pos k) Y)
    (sh : M.Split k id H) (hy0 : Y.toBlocks₁₁ = b.X) :
    ∃ d : Book g ι (m.plus A), b.Into d (.plus m A) ∧ d.pos = Sum.elim b.pos k ∧
      d.p = Sum.elim b.p (fun _ => false) ∧ d.X = Y ∧ d.aim = fromRows b.aim H := by
  let s := b.stack.plus (A := A) (fun _ => token)
  obtain ⟨d, h, hp, hq, _, h'⟩ := b.expand (.plus ..) s _
    ((s.legal_iff _).mp hy) sy (b.split_aim.rows sh)
    hy0 rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact ⟨d, h, hp, hq, h'⟩

end Book
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
