module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Descent
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Unbraid

/-!
# Grid step for approximate certificates

Use `Descent.kernel`, the same small-defect estimate as in the
universal property proof. A finite relation is lifted back to a
coproduct up to an error through the kernel; most of this error
comes from finitely many old relations by naturality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {C V : Ac.{0}} {A E : C} {F G : AF C V} {M N : Type}
  {r : M → Mor A E} {β : N → AT F G}
  {s : Stencil (F A) M}
  {P : C → Prop}

def edge (β : N → AT F G) (K : C) : N → Mor (F K) (G K) :=
  fun n => (β n).app K

def joint (r : M → Mor A E) (β : N → AT F G) :
    M × N → Mor (F A) (G E) :=
  fun x => edge β A x.2 ≫ₐ G.map (r x.1)

variable {Y : V} {d : Finset M} (R : Room A d) (a : M → Vec N Y (F A))

/-- The vector in the bigger coproduct. -/
private def image (R : Room A d) (β : N → AT F G) (a : M → Vec N Y (F A)) :
    Mor Y (G R.D) :=
  ∑ m ∈ d, dot (edge β A) (a m) ≫ₐ G.map (R.j m)

private lemma image_total :
    image R β a ≫ₐ G.map (R.total r) = dot (joint r β) (rows d a) := by
  rw [image, Mor.sum_seq, rows, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Mor.seq_assoc, ← G.map_seq, R.total_eq r m hm, dot_seq, dot_fold]
  rfl

private lemma image_proj (m) (hm : m ∈ d) :
    image R β a ≫ₐ G.map (R.p m) = dot (edge β A) (a m) := by
  rw [image, Mor.sum_seq, Finset.sum_eq_single m]
  · rw [Mor.seq_assoc, ← G.map_seq, R.diag m hm, G.map_aid, Mor.seq_aid]
  · intro i hi ne
    rw [Mor.seq_assoc, ← G.map_seq, R.off i hi m hm ne, G.map_zero, Mor.seq_zero]
  · exact fun u => (u hm).elim

private lemma dot_natural {K : C} (w : Vec N Y (F K)) (f : Mor K A) :
    dot (edge β K) w ≫ₐ G.map f = dot (edge β A) (send (F.map f) w) := by
  rw [dot_seq, dot_send]
  congr 2
  exact funext fun n => ((β n).natural f).symm

variable [Abel V] [Measured V]

/-- Given a presentation of the image through the edge row on the
kernel, this is precisely a vertical error as in Unbraid. -/
private lemma through
    (h : Solved s (fun m => F.map (r m)))
    {K : C} {k : Mor K R.D} (e : k ≫ₐ R.total r = 0)
    {Z} {p : Mor Z Y} {w : Vec N Z (F K)}
    (eq : p ≫ₐ image R β a = dot (edge β K) w ≫ₐ G.map k) :
    Almost (s.attach (edge β A)) (restrict p (rows d a)) := by
  rw [restrict_rows]
  refine unbraid (u := fun m => F.map (k ≫ₐ R.p m)) _ h ?_ w _ ?_
  · simp only [← F.map_seq, ← F.map_sum, Mor.seq_assoc, ← Mor.seq_sum]
    rw [← Room.total, e, F.map_zero]
  · intro m hm
    rw [← seq_dot, ← image_proj R a m hm, ← Mor.seq_assoc, eq, Mor.seq_assoc,
      ← G.map_seq, dot_natural]

theorem join [LengthComplete V] (dsc : Descent r β P)
    (h : Solved s (fun m => F.map (r m))) :
    Solved (s.attach (edge β A)) (joint r β) := by
  intro Y v hv
  apply approx_step
  intro ε hp
  obtain ⟨d,hk,a,rfl⟩ := ((dsc.kernel (half_pos hp)).and (exists_rows v)).exists
  obtain ⟨R,hr⟩ := room dsc.base (fun _ => dsc.sum) d
  obtain ⟨K,k,e,ex,defect⟩ := hk R.D (R.total r) hr fun m hm => ⟨_, R.total_eq r m hm⟩
  have img : (image R β a).range ≤ (G.map k).range := by
    rw [ex.range, Mor.range_le_ker_iff, image_total, hv]
  obtain ⟨Z,p,w,b,eq⟩ := lift (half_lt_self hp) defect img
  exact ⟨Z,p,b,through R a h e eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
