module
public import OAI.NumberTheory.RankCircuits.Crystal.Quad
public import OAI.NumberTheory.RankCircuits.EC.Zeta

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Sheet

variable {s : Sheet}

private def num (a b c : s.Pole) (r m : ℤ) (t : s.GG) :=
  s.T.psi c.u (s.lin r m t) *
  s.T.psi a.u t.1.val.up *
  s.T.psi b.u t.2.val.up

private def defect (a b c : s.Pole) (r m : ℤ) (t : s.GG) :=
  s.η c (s.combine r m t) - ((r:ℂ) * s.η a t.1 + (m:ℂ) * s.η b t.2)

private theorem fiber_defect (a b c : s.Pole) (r m : ℤ) :
    s.Fiber (r^2+1) (r*m) (r • c.u + a.u) (num a b c r m * defect a b c r m) := by
  intro t
  let g := fun x => (s.T.psi c.u (r • x + m • t.val.up)
    * phase ((r*m) • t.val.up) x) * s.T.psi a.u x * s.T.psi b.u t.val.up
  let z := r • c.u + a.u + (r*m) • t.val.up
  have q := sec_line (s:=s) (s.T.sec_psi c.u) r m t
  rw [mul_one,mul_one] at q
  have h : s.T.Sec (r^2+1) z g :=
    ((q.mul (s.T.sec_psi _)).mul_const _).adjust rfl (add_right_comm ..)
  have eq (x : s.G) : g x.val.up =
      num a b c r m (x,t) * phase ((r*m) • t.val.up) x.val.up := by
    dsimp only [num,g,lin]
    ac_rfl
  have left := h.withZeta r (m • t.val + c.val) (fun y hy => by
    have : s.T.psi c.u (r • y + m • t.val.up) = 0 := by simpa [add_assoc]
    simp [g,this])
  have right := (h.residue a.val (fun y hy => by
    have : s.T.psi a.u y = 0 := by simpa
    simp [g,this])).const_mul (r : ℂ)
  refine ⟨_, ((left.sub right).sec (fun _ => sub_self _)).sub
    (h.const_mul ((m : ℂ) * s.η b t)), fun x => ?_⟩
  have lin : r • pr x.val.up + (m • t.val + c.val) =
      (s.combine r m (x,t)).val + c.val := by simp [combine,add_assoc]
  rw [s.T.withZeta_of_ne _ _ _ (lin.symm ▸ c.avoids _),lin,
    s.T.residue_eq, pr_up,ite_eq_right (a.avoids x),eq]
  simp only [Pi.mul_apply,defect,η]
  ring

private theorem quad_defect (a b c : s.Pole) (r m : ℤ) :
    s.Quad (r^2+1) (m^2+1) (r*m) (r • c.u + a.u) (m • c.u + b.u)
      (num a b c r m * defect a b c r m) := by
  refine ⟨fiber_defect _ _ _ _ _,?_⟩
  have h : (num a b c r m * defect a b c r m) ∘ Prod.swap =
      num b a c m r * defect b a c m r := by
    funext t; simp [num,defect,lin,combine,add_comm,mul_right_comm]
  rw [h,mul_comm]
  exact fiber_defect _ _ _ _ _

variable [Clean s]
open Series

abbrev stone (a b : s.Pole) := (crystal a).tensor (crystal b)

theorem stone_pull (a b : s.Pole) (i j) :
    ((center a).tensor (center b)).Pull (i,j) id (stone a b) (i,j) :=
  by
    have h := (
      (center_pull_crystal (a:=a) (d:=i)).trans
        (pull_fst (T:=crystal b) (e:=0))).tensor
      ((center_pull_crystal (a:=b) (d:=j)).trans
        (pull_snd (S:=crystal a) (d:=0)))
    rwa [Prod.mk_add_mk,add_zero,zero_add] at h

end Sheet

theorem Fog.bint (p : Fog) (i : ℤ) : p.B 0 i :=
  p.ble.mpr (p.nonarch.apply_intCast_le_one (by simp) (map_one _) p.v.map_neg)

namespace Sheet
open Series
variable {s : Sheet} [Clean s] [Full s] [Finite s.G]

theorem bead_combine (a b c : s.Pole) (r m : ℤ) {i j : ℕ}
    (hi : 2*r^2 + 3 ≤ i) (hj : 2*m^2 + 3 ≤ j) :
    (stone a b).Fr (i,j) (s.bead c ∘ s.combine r m) := by
  have unit (t) : s.p.Tight 0 (num a b c r m t) :=
    ((psi_clean c (by rw [pr_lin];exact (s.combine ..).property)).mul₀
      (psi_clean a (by rw [pr_up]; exact t.1.property))).mul₀
      (psi_clean b (by rw [pr_up]; exact t.2.property))
  have d : (stone a b).Fr (i,j) (defect a b c r m) := by
    refine Fr.pull (f:=defect a b c r m) ?_ (stone_pull a b i j)
    refine quad_ratio ?_ unit (quad_defect ..) ?_ (-r) m 1 (by ring)
      (by rw [neg_sq];omega) (by omega)
    · exact (((quad_line (s.T.sec_psi c.u) r m).mul (quad_left (s.T.sec_psi a.u))).mul
        (quad_right (s.T.sec_psi b.u))).adjust (by ring) (by ring) (by ring) (by abel) (by abel)
    · exact fun t => (unit t).down.lmul ((Clean.eta _ _).sub
        (((s.p.bint r).lmul (Clean.eta _ _)).add
         ((s.p.bint m).lmul (Clean.eta _ _))))
  let f := (r:ℂ) • (s.bead a ∘ Prod.fst) + (m:ℂ) • (s.bead b ∘ Prod.snd)
  have h : (stone a b).At 0 f :=
    (bead_at.fst.smul (s.p.bint r)).add (bead_at.snd.smul (s.p.bint m))
  rw [show s.bead c ∘ s.combine r m = s.p.s • defect a b c r m + f by
    funext t
    simp [defect,bead,f]
    ring]
  exact add_zero (i,j) ▸ (d.smul (s.p.ts.down.mono (by decide))).add h.fr

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
