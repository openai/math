module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Shovel
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Foiled

/-!
# Exactness at a raised width
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT FullTest
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


private def poured (M : Machine I) (y : Turn s l) (D : I → Tokens) (x : Col → ℚ) :
    Sheet M.N Idle :=
  ⟨(Batch.text M y.Y).mul (.text M D), ⟨x,fun _ => x,0⟩⟩

variable {D : I → Tokens}

private theorem pour (M : Machine I) {y : Turn s l} {x : Col → ℚ}
    (u : Usage s.U s.K s.F (mixed I) D)
    (apart : ∀ᶠ i in s.U.f, Disjoint (y.Y i) (D i)) (sup : s.F.supports x)
    (w : ∀ᶠ i in s.U.f, (D i).width + (y.Y i).width = x) :
    BroadL M s (mixed I) (poured M y D x) := by
  have a := clean_text M y.Y s.U
  have b := clean_text M D s.U
  have used := a.use_mul b
  rw [use_text, use_text] at used
  have t := (y.usage.union u).mono used
  have c := a.cat b (by simpa [Fresh])
  refine (Broad.ofParcel ⟨⟨Approaches.const sup,t.toAllowed, ?_⟩,t,1,?_⟩).relax
  · change ∀ᶠ i in s.U.f, ∀ j,
      let r := (((Batch.text M y.Y).mul (.text M D)) i).term j
      deg (word r) = r.g ∧ (word r).width = x
    filter_upwards [c,w] with i h e
    rintro ⟨j,k⟩
    refine ⟨(h j k).1,?_⟩
    rw [(h j k).2.2, Tokens.width_union (h j k).2.1, word_text, word_text,
      add_comm, e]
  · simp [poured]

variable [Serre.Available.{0}] {S : Stock M} {z : Stamp M}
  {y : Turn S.s l} {n : ℕ} {X : Board M Idle n}

theorem read_raised (b : Bare S.s l) (f : z.Final S.s) (bright : S.BrightL)
    (h : ∀ v, BroadL M S.s (mixed I) (X.obj v))
    (o : ∀ v, y.Opens (X.obj v)) (pass : S.MarkedPositive X)
    (e) (u : Usage S.U S.s.K S.F (mixed I) D)
    (apart : ∀ᶠ i in S.U.f, Disjoint (y.Y i) (D i))
    (pd : ∀ v, ∀ᶠ i in S.U.f, Disjoint ((X.obj v).box.use i) (D i))
    (r : Raised y D) :
    S.ReadsBoard ((X.wl (marked z y.Y e)).wl ((peg D 0).sheet M)) := by
  obtain ⟨q,qy,sup,w⟩ := b.raised u.toAllowed r
  let p := poured M y D (pin l q)
  have pouredWide : BroadL M S.s (mixed I) p := pour M u apart sup w
  have fresh (v) : Fresh S.U p.box (X.obj v).box := by
    have used := (clean_text M y.Y S.U).use_mul (clean_text M D S.U)
    rw [use_text, use_text] at used
    filter_upwards [used, (o v).disjoint, pd v] with i used_i d d'
    exact (Finset.disjoint_union_left.mpr ⟨d,d'.symm⟩).mono_left used_i
  have inside (v) : Inside S.F (p.tag.width + (X.obj v).tag.width) := by
    intro c hc
    have : c = l.col := by simpa [show S.F = {l.col} from b.face] using hc
    subst c
    change 0 < pin l q l.col + _
    rw [pin_at]
    exact_mod_cast (o v).positive.trans_le (add_le_add_left qy _)
  rw [← Stock.reads_assoc]
  apply (S.reads_prefix X (q := marked z y.Y e * (peg D 0).sheet M) (Rib.braid _ _)).mpr
  apply (S.reads_prefix X (q := z.sheet _ * p) (Rib.assoc _ _ _)).mpr
  exact ⟨fun v => bright ((pouredWide.stamped f (h v) (fresh v)).glint (by
    change Inside S.F (0 + p.tag.width + (X.obj v).tag.width)
    rw [zero_add]
    exact inside v)),
    pass.final f pouredWide h fresh inside⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
