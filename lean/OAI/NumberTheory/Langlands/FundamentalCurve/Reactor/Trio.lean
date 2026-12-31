module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Double

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


structure Trio (X Z L : Plate) (i : X.obj → L.obj) (k : Z.obj → L.obj)
    {n} (F : FlagChain X.obj n) (G : FlagChain Z.obj n) (B : FlagChain L.obj n) : Prop
    extends Double X Z L i k where
  regX : X.c.IsGrade F
  regZ : Z.c.IsGrade G
  weave j : B.cut j = i (F.cut j) ⊔ k (G.cut j)

namespace Trio

variable {X Z L : Plate} {i : X.obj → L.obj} {k : Z.obj → L.obj}
    {n} {F : FlagChain X.obj n} {G : FlagChain Z.obj n} {B : FlagChain L.obj n}
    (t : Trio X Z L i k F G B)


lemma exists_trio (d : Double X Z L i k)
    (rx : X.c.IsGrade F) (rz : Z.c.IsGrade G) :
    ∃ C, Trio X Z L i k F G C :=
  ⟨⟨fun j => i (F.cut j) ⊔ k (G.cut j),
    fun _ _ h => sup_le_sup (d.fst.mono (F.mono h)) (d.snd.mono (G.mono h)),
    by simp [d.fst.foot.bot,d.snd.foot.bot],by simpa using d.top⟩,
    d,rx,rz,fun _ => rfl⟩

include t

lemma swap : Trio Z X L k i G F B :=
  ⟨t.toDouble.swap,t.regZ,t.regX,fun j => (t.weave j).trans (sup_comm ..)⟩

lemma regL : L.c.IsGrade B := fun j => by
  rw [t.weave,t.toDouble.reg]
  exact ⟨t.regX _,t.regZ _⟩

lemma lo j : B.lo j = i (F.lo j) ⊔ k (G.lo j) := t.weave _
lemma hi j : B.hi j = i (F.hi j) ⊔ k (G.hi j) := t.weave _

def cell (j) (x : F.Cell j) : B.Cell j :=
  ⟨i x.val ⊔ k (G.lo j),
    by rw [t.lo]; exact sup_le_sup (t.fst.mono x.lower) le_rfl,
    by rw [t.hi]; exact sup_le_sup (t.fst.mono x.upper) (t.snd.mono (G.le _))⟩

lemma val j (x : F.Cell j) : (t.cell j x).val = i x.val ⊔ k (G.lo j) := rfl

lemma mono j : Monotone (t.cell j) :=
  fun _ _ h => sup_le_sup (t.fst.mono h) le_rfl

lemma rank j (x : F.Cell j) : rk (t.cell j x) = rk x := by
  rw [RankIcc.rk_eq,RankIcc.rk_eq,t.val,t.lo,t.toDouble.rank,t.toDouble.rank]
  ring

lemma inf j (x y : F.Cell j) :
    t.cell j (x ⊓ y) = t.cell j x ⊓ t.cell j y := by
  have s : t.cell j (x ⊔ y) = t.cell j x ⊔ t.cell j y := by
    apply RankIcc.ext
    simp only [RankIcc.val_sup,t.val,t.fst.foot.sup]
    rw [sup_assoc (i x.val) (k _),sup_left_comm (k _),sup_idem,sup_assoc]
  apply eq_of_le_of_rk_ge (le_inf (t.mono _ inf_le_left) (t.mono _ inf_le_right))
  have e := rk_sup_add_rk_inf (t.cell j x) (t.cell j y)
  rw [← s,t.rank,t.rank,t.rank] at e
  rw [t.rank]; linarith [rk_sup_add_rk_inf x y]

lemma onto (j) (u : B.Cell j) (h : u ≤ t.cell j ⊤) : ∃ x, t.cell j x = u := by
  have bot : i (F.lo j) ⊔ k (G.lo j) ≤ u.val := by rw [← t.lo];exact u.lower
  have top : u.val ≤ i (F.hi j) ⊔ k (G.lo j) := h
  obtain ⟨x,hx⟩ := t.fst.onto (u.val ⊓ i (F.hi j))
    (inf_le_right.trans (t.fst.mono le_top))
  have a : F.lo j ≤ x := t.fst.foot.le.mp (by
    rw [hx]; exact le_inf (le_sup_left.trans bot) (t.fst.mono (F.le j)))
  have b : x ≤ F.hi j := t.fst.foot.le.mp (by rw [hx]; exact inf_le_right)
  refine ⟨⟨x,a,b⟩,RankIcc.ext ?_⟩
  change i x ⊔ k (G.lo j) = _
  rw [hx,inf_sup_assoc_of_le _ (le_sup_right.trans bot),inf_eq_left.mpr top]

lemma reg j (x : F.Cell j) : L.c.reg (t.cell j x).val ↔ X.c.reg x.val := by
  rw [t.val,t.toDouble.reg]
  exact and_iff_left (t.regZ _)

lemma degree j (x : F.Cell j) (h : X.c.reg x.val) :
    (L.c.cell B t.regL j).deg (t.cell j x) = (X.c.cell F t.regX j).deg x := by
  have a : X.c.reg (F.lo j) := t.regX _
  have b : Z.c.reg (G.lo j) := t.regZ _
  change L.c.deg (t.cell j x).val - L.c.deg (B.lo j) = X.c.deg x.val - X.c.deg (F.lo j)
  rw [t.val,t.lo,t.toDouble.degree h b, t.toDouble.degree a b,add_sub_add_right_eq_sub]

def incl (x : ∀ j, F.Cell j) : ∀ j, B.Cell j :=
  fun j => t.cell j (x j)

end Trio
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
