module

import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.WeightMonodromy.Realize
public import OAI.NumberTheory.Langlands.Turntable
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Profiles
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Auxiliary
import OAI.NumberTheory.Langlands.EN.Spin.WireMove
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
Motion of a realized scalar.
-/

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.EN.Spin

variable {G : Geo finiteKit} [Env] [Control G] [Split G] [HeatGrade]
  {I : Type} {H : Submodule ℝ (I → ℝ)}
  (r : Spin H) (S : Socket G) (j : JAction G H)
  {X Y Z : S.W.HC}

@[expose] public def Moving (f : I → Mor X Y) : Prop :=
  (r.gp S j).Arrow (X := S.W.row X) (Y := S.W.row Y)
    fun i => (S.W.eval (r.h i)).map (f i)

public lemma fixed (f : Mor X Y) : r.Moving S j (fun _ => f) :=
  static r S j (X := S.W.row X) (Y := S.W.row Y) f

variable {r S j}
public lemma Moving.seq {f : I → Mor X Y} {g : I → Mor Y Z}
    (hf : r.Moving S j f) (hg : r.Moving S j g) :
    r.Moving S j (fun i => f i ≫ₐ g i) := by
  simp only [Moving,AF.map_seq]
  exact (r.gp S j).seq hf hg

public lemma moving_sum {κ : Type} [Fintype κ] {f : I → κ → Mor X Y}
    (hf : ∀ k, r.Moving S j (fun i => f i k)) :
    r.Moving S j (fun i => ∑ k, f i k) := by
  simp only [Moving,AF.map_sum]
  exact (r.gp S j).sum (fun k _ => hf k)

end OAI.NumberTheory.Langlands.EN.Spin

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN MT

variable [Env] {B : Bank} [B.OK] {p : ℕ} [Fact p.Prime] {s : ℝ}
  {O : Optic B p .base} [O.OK]
  {C : WChip B.geo p .base s}
  {I : Type} {H : Submodule ℝ (I → ℝ)}
  (r : Spin H) (j : JAction B.geo H)

local notation "S" => B.geo.socket

public theorem Realizes.move [HeatGrade] (realizes : C.Realizes O) (z : I → AinfC p)
    (l : ℕ) (k : ℤ) (A : Sample p 1) (b : I → Stack p l A)
    (hb : ∀ i, 0 < r.h i → Stack.map p l A.embed (b i) = proj p l k (z i))
    (f : I → Image)
    (ff : ∀ i, f i = shiftTo p k (flat p s (r.h i)))
    (fit : ∀ i, WFit .base A l (f i))
    (top : ∀ i, TopLE (f i) (max 0 (r.h i)))
    (good : ∀ e : I → Lab.Gate
        ((Lab.ofFinite (Stack p l A)).prod (.ofFinite (Z p l)))
        ((Lab.ofFinite (Stack p l A)).prod (.ofFinite (Z p l))),
      (∀ i x y, e i (x,y) = (x + b i * scalar A l y,y)) →
      j.good fun i => EN.push (e i).symm ((O.stack A l (f i)).state ⊗ₑ 0)) :
    r.Moving (S) j (fun i => C.act (Z p l) (z i)) := by
  obtain rfl : f = _ := funext ff
  let d := (scalar A l).toAddMonoidHom
  let q i := (AddMonoidHom.mulLeft (b i)).comp d
  let u i := aux O A l (r.h i) (shiftTo p k (flat p s (r.h i)))
  refine r.via_shear (S) j d q u ?_ ?_ ?_ ?_
  · intro e he
    refine j.congr (good e he) (fun i => ?_)
    dsimp only [u]
    rw [scan_aux O (fit i) (top i)]
  · intro i
    exact (realizes.push A l k (valid_flat ..) (fit i)).trans (C.val_flat ..)
  · intro i x hx
    obtain ⟨y,rfl⟩ := Sb.mem_iff.mp hx
    have h := realizes.monic A l k (valid_flat ..) (fit i)
    intro e
    have : y = 0 := h.eq_zero.mp (by rw [Mor.seq_apply]; exact e)
    rw [this]
    simp
  · intro i x hx
    by_cases hr : 0 < r.h i
    · obtain ⟨y,rfl⟩ := Sb.mem_iff.mp hx
      have e := realizes.act A l k (valid_flat ..) (fit i) _ _ (hb i hr)
      have t := congrArg (fun g => Mor.act g y) e
      simp only [Mor.seq_apply] at t
      dsimp only [q]
      rw [Socket.castAt_comp,Mor.seq_apply]
      exact t
    · have bot : u i = ⊥ := by
        apply (S).scan_injective
        rw [Socket.scan_bot]
        exact le_antisymm (((S).scan_le ..).trans
          (by rw [max_eq_left (not_lt.mp hr), Em.c_zero])) ((S).scan_nonneg ..)
      rw [bot] at hx
      have : x = 0 := hx
      simp [this]

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
