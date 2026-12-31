module
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Carries.Porthole
public import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-! # Eye agreement for raw matrices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye
open scoped Ac

-- The basic definition and whiskering lemmas from ../../Rees/Kiosk/Scrip (there private).
variable {D : Bench} {G : Type} [AddCommGroup G] {A : Graded D.N G}
  {d q : Pkt D.N G} {H : Heart} {e : D.Eye H}

def Sheen (e : D.Eye H) (f g : Mat A D.A d q) :=
  ∀ i j, e.map (f.at i j).arr = e.map (g.at i j).arr

lemma Sheen.wr {f g : Mat A D.A d q} (h : Sheen e f g) (r) :
    Sheen e (f.wr r) (g.wr r) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  by_cases d : k = l
  · subst d; rw [Mat.wr_same, Mat.wr_same]
    let u : Ent A e.active (d.term i) (q.term j) :=
      Car.mk (e.map (g.at i j).arr)
    have a : e.Carries (f.at i j) u := h i j
    have b : e.Carries (g.at i j) u := rfl
    exact Eq.trans (a.wr _) (Eq.symm (b.wr _))
  · rw [Mat.wr_ne _ _ _ _ d, Mat.wr_ne _ _ _ _ d]

lemma Sheen.wl {f g : Mat A D.A d q} (h : Sheen e f g) (r) :
    Sheen e (f.wl r) (g.wl r) := by
  rintro ⟨k, i⟩ ⟨l, j⟩
  by_cases d : k = l
  · subst d; rw [Mat.wl_same, Mat.wl_same]
    let u : Ent A e.active (d.term i) (q.term j) :=
      Car.mk (e.map (g.at i j).arr)
    have a : e.Carries (f.at i j) u := h i j
    have b : e.Carries (g.at i j) u := rfl
    exact Eq.trans (a.wl _) (Eq.symm (b.wl _))
  · rw [Mat.wl_ne _ _ _ _ d, Mat.wl_ne _ _ _ _ d]
lemma sumMap (e : D.Eye H) {X Y : D.N} {ι : Type} (s : Finset ι)
    (f : ι → D.Arr X Y) :
    e.map (∑ i ∈ s, f i) = ∑ i ∈ s, e.map (f i) :=
  map_sum (AddMonoidHom.mk' e.map e.map_add) f s

private lemma arr_sum {x y : Atom D.N G} {ι : Type} (s : Finset ι)
    (f : ι → Ent A D.A x y) :
    (∑ i ∈ s, f i).arr = ∑ i ∈ s, (f i).arr :=
  map_sum (AddMonoidHom.mk' Car.arr (fun _ _ => rfl)) f s
lemma seq_glimmer {x y z : Atom D.N G} {f g : Ent A D.A x y}
    {u v : Ent A D.A y z} (a : e.map f.arr = e.map g.arr)
    (b : e.map u.arr = e.map v.arr) :
    e.map (f.seq u).arr = e.map (g.seq v).arr := by
  let k : Ent A e.active x y := Car.mk (e.map g.arr)
  let l : Ent A e.active y z := Car.mk (e.map v.arr)
  have h : e.Carries (f.seq u) (k.seq l) := Carries.seq a b
  have i : e.Carries (g.seq v) (k.seq l) := Carries.seq rfl rfl
  exact Eq.trans h (Eq.symm i)

lemma Sheen.seq {r} {f g : Mat A D.A d q} {u v : Mat A D.A q r}
    (h : Sheen e f g) (k : Sheen e u v) :
    Sheen e (f.seq u) (g.seq v) := by
  intro i j
  rw [Mat.seq_at, Mat.seq_at, arr_sum, arr_sum, sumMap, sumMap]
  exact Finset.sum_congr rfl fun _ _ => seq_glimmer (h _ _) (k _ _)

lemma Sheen.eval {f g : Mat A D.A d q} (h : Sheen e f g) (i j) :
    e.map (f.at i j).eval = e.map (g.at i j).eval := by
  let k : Ent A e.active _ _ := Car.mk (e.map (g.at i j).arr)
  have a : e.Carries (f.at i j) k := h i j
  have b : e.Carries (g.at i j) k := rfl
  exact Eq.trans a.eval b.eval.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye
