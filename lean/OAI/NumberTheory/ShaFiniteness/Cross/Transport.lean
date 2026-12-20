module

public import OAI.NumberTheory.ShaFiniteness.Cross.Gate
public import OAI.NumberTheory.ShaFiniteness.Cross.Ready

/-!
# Comparison on a horizontal bar
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Run
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

omit [TapeTheory] [FlagTheory] in
private theorem via {X Y : Type*} [Flags X] [Flags Y] {m : Mesh d}
    {x y : X} {f g} (hx : m.Data x f) (hy : m.Data y g)
    {σ : Obj X → Obj X} {t : Obj X → Obj Y}
    {a b} (hs : Push a σ) (ht : Push b t) :
    (∫ w, dist (t (σ (cut x w))) (t (cut y w))) =
      d * ∑ i, dist (t (σ (f i))) (t (g i)) := by
  have hx' : m.Data (push σ x : X) _ := hx.via hs
  have hx'' : m.Data (push t (push σ x : X) : Y) _ := hx'.via ht
  have hy'' : m.Data (push t y : Y) _ := hy.via ht
  rw [← hx''.d1_eq hy'', ← integral_dist_cut]
  simp_rw [ht.cut_push, hs.cut_push]

variable [BasicPriceTheory] {M N : (S.slot s).obj.Cut}

theorem comparison (hM : r.Ready M) (hN : r.Ready N)
    {k} (hk : R.Fixed k) (u : FinEmb D.K p) {P} (hP : 0 ≤ P) :
    (∫ t, dist ((S.V d).trace ⟨p,u⟩ P (S.sendMotion d k (cut (r.flag M) t)))
               ((S.V d).trace ⟨p,u⟩ P (cut (r.flag N) t))) ≤
      d * (dist (R.bar s u P (((S.slot s).vert (Op.gate k)).map M)) (R.bar s u P N) +
        r.path.charge M (r.slide M) ⟨p,u⟩ hP + r.path.charge N (r.slide N) ⟨p,u⟩ hP) := by
  rw [via (Y := F ((S.V d).bar ⟨p,u⟩ P).Cut) (r.data M) (r.data N)
      (S.sendMotion d k).toPush ((S.V d).grade_trace ⟨p,u⟩ hP).toPush]
  refine mul_le_mul_of_nonneg_left ?_ r.pos.le
  have h : (S.slot s).Stable (((S.slot s).vert (Op.gate k)).map M) :=
    hM.stable.map (D.rat_lift (Op.rat_gate k))
  exact (r.symmetry hk).comparison _ hP hM.ok hN.ok
    (r.stable_trace h u hP) (r.stable_trace hN.stable u hP)

end OAI.NumberTheory.ShaFiniteness.Cross.Run
