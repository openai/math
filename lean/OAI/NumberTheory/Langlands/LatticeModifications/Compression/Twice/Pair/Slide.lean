module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Motion

/-!
# Noise translation compensating message shifts

Fine noise n becomes nn = n plus a small compensation. Then
signal index at coarse message and ℓ+n agrees with the fine signal
index using nn, up to a hot tile shift and a low-entropy correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

open FinLaw

namespace Pair

variable (p : Pair s) (m : Match s)

abbrev Side := s.Guest.prod p.Rix
def sideOf (i : p.Room) : p.Side := (i.2, p.r i)
def v (i : p.Room) := (m.e.symm i.2).1
def z (i : p.Room) := (s.refine.symm (p.rest i)).1
def j (i : p.Room) := (s.refine.symm (p.rest i)).2

def δ (x : p.Side) :=
  (p.cx x.1.1).1 + (s.restSlice.strip.atV x.1.2.1 + p.rem.atV x.2) +
  m.correction x.1 - (p.fx (m.e.symm x.1).1).1

def step (x : p.Side) := p.fb.loc (f_pos s) (p.δ m x)
def nn (i : p.Room) : p.N := p.n i + p.step m (p.sideOf i)

def q (v : V ι) : p.A := p.a.q (v, 0)

def coarseSum (i : p.Room) : p.A :=
  p.cat i + p.cs.msgVal p.cm (p.wRead i) + p.cs.nodeVal s.c.σ (p.u i)
def fineSum (i : p.Room) : p.A :=
  p.cat i + p.fs.msgVal p.fm (p.v m i) + p.fs.nodeVal s.f.σ (p.nn m i)

omit [AddCommGroup B] in
lemma v_z (i : p.Room) : m.e.symm i.2 = (p.v m i, p.z i) := Prod.ext rfl (m.z _)

omit [AddCommGroup B] in
lemma corr_mem (x : s.Guest) : m.correction x ∈ p.netP :=
  fun i => ticks_le p.rem.tick (ticks_le s.residue.tick (m.tick x i))

omit [AddCommGroup B] in
lemma top_mem (i : p.Tix) : p.top.atV i ∈ p.netP :=
  fun k => ticks_le p.rem.tick (ticks_le s.restSlice.strip.tick (p.top.grid i k))

namespace Fit
variable {p} {g : Game s H D w T} (h : p.Fit g)
include h

lemma fx_mem (v : F) : (p.fx v).1 ∈ p.netP := by
  have k := h.f_valid.mem v
  change p.fx v ∈ grid (p.fb.mesh s.f.σ) B at k
  rw [p.fm_mesh] at k
  exact mem_grid_iff.mp k

lemma cx_mem (v : C) : (p.cx v).1 ∈ p.netP := by
  have k := h.c_valid.mem v
  change p.cx v ∈ grid (p.cb.mesh s.c.σ) B at k
  rw [p.cm_mesh] at k
  exact mem_grid_iff.mp k

lemma δ_mem (x : p.Side) : p.δ m x ∈ net (p.fb.mesh s.f.σ) := by
  rw [p.fm_mesh]
  exact p.netP.sub_mem (p.netP.add_mem (p.netP.add_mem (h.cx_mem _) (p.netP.add_mem
    (fun i => ticks_le p.rem.tick (s.restSlice.strip.grid _ i)) (p.rem.grid _)))
      (p.corr_mem m _)) (h.fx_mem _)

lemma q_add {u v : V ι} (hu : u ∈ p.netP) (hv : v ∈ p.netP) :
    p.q (u + v) = p.q u + p.q v := by

  unfold q
  rw [show (u + v, (0 : B)) = (u, 0) + (v, 0) by simp]
  exact h.models.add _ (mem_grid_iff.mpr hu) _ (mem_grid_iff.mpr hv)

lemma node_step (x : p.Side) :
    p.fs.nodeVal s.f.σ (p.step m x) = p.q (p.δ m x) :=
  h.f_valid.node_eq h.f_full (h.δ_mem m x)
    (p.fb.loc_spec (f_pos s) (h.δ_mem m x))

omit h in
lemma node_bridge (p : Pair s) (n : p.N) :
    p.cs.nodeVal s.c.σ (p.bridge n) = p.fs.nodeVal s.f.σ n := by
  change p.q (p.cb.point s.c.σ _) = p.q (p.fb.point s.f.σ _)
  rw [p.c_point, p.f_point, p.bridge_at]

lemma agreement [Subsingleton B] (i : p.Room) :
    p.coarseSum i + p.q (m.correction i.2) =
    p.fineSum m i + p.q (p.top.atV (p.t i)) := by
  have c : p.cs.msgVal p.cm (p.wRead i) = p.q (p.cx (p.wRead i)).1 :=
    congrArg p.a.q (Prod.ext rfl (Subsingleton.elim ..))
  have f : p.fs.msgVal p.fm (p.v m i) = p.q (p.fx (p.v m i)).1 :=
    congrArg p.a.q (Prod.ext rfl (Subsingleton.elim ..))
  have l : p.fs.nodeVal s.f.σ (p.ell i) = p.q (p.f.strip.atV (p.ell i)) := by
    change p.q (p.fb.point s.f.σ _) = _
    rw [p.f_point]

  have eq :
      p.q (p.cx (p.wRead i)).1 + p.q (p.f.strip.atV (p.ell i)) + p.q (m.correction i.2) =
      p.q (p.fx (p.v m i)).1 + p.q (p.δ m (p.sideOf i)) + p.q (p.top.atV (p.t i)) := by
    have a := h.cx_mem (p.wRead i)
    have b := p.f.strip.grid (p.ell i)
    have c := h.fx_mem (p.v m i)
    have d := h.δ_mem m (p.sideOf i)
    rw [p.fm_mesh] at d
    rw [← h.q_add a b, ← h.q_add (p.netP.add_mem a b) (p.corr_mem m _),
      ← h.q_add c d, ← h.q_add (p.netP.add_mem c d) (p.top_mem _),
      ell, p.pack_at, δ]
    congr 1
    simp only [sideOf, v, wRead, r, rest]
    abel
  have add (n k) : p.fs.nodeVal s.f.σ (n+k) = p.fs.nodeVal s.f.σ n + p.fs.nodeVal s.f.σ k :=
    h.f_valid.node_add h.f_full _ _
  rw [coarseSum, fineSum, u,node_bridge,c,f,nn,add,add,l,h.node_step]
  rw [← sub_eq_zero]
  convert sub_eq_zero.mpr eq using 1
  abel

lemma δ_bound (x : p.Side) :
    ‖p.δ m x‖ ≤
      ‖(s.f.m (m.e.symm x.1).1).1 -
        ((s.c.m x.1.1).1 + s.restSlice.strip.atV x.1.2.1 + m.correction x.1)‖ + 3 * s.g := by
  have a := h.c_matches x.1.1
  have b := h.f_matches (m.e.symm x.1).1
  have c := p.rem.bound x.2

  generalize hy : ((s.f.m (m.e.symm x.1).1).1 - _) = y
  rw [show p.δ m x = -y + (((p.cx x.1.1).1 - (s.c.m x.1.1).1) -
    ((p.fx (m.e.symm x.1).1).1 - (s.f.m (m.e.symm x.1).1).1) + p.rem.atV x.2)
    by rw [← hy, δ]; abel]
  refine (norm_add_le ..).trans (add_le_add (norm_neg _).le ((norm_add_le ..).trans ?_))
  exact (add_le_add ((norm_sub_le ..).trans (add_le_add a b)) c).trans (le_of_eq (by ring))

lemma δ_tiny (j : ι) :
    (unif p.Side).expect (fun x => ‖p.δ m x‖) ≤ ((d.L + 3) * d.ε) * s.f.σ j := by
  refine (expect_mono _ (fun x _ => h.δ_bound m x)).trans ?_
  rw [expect_add, expect_const, s.setup.fine]
  erw [unif_prod, expect_prod]
  simp only [expect_const]
  refine (add_le_add m.err le_rfl).trans ?_
  rw [← add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left s.setup.g_le (by linarith [d.pos])

end Fit
end Pair
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
