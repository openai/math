module

public import OAI.NumberTheory.ShaAV.SF.Jets.Protect
public import OAI.NumberTheory.ShaFiniteness.Jets.Finish

/-!
# Torsion endpoint, assembly

Combining the ordinary drags, which up to exceptional columns
are plain. Use the product of column projectors; the rank costs
simply add. The distinguished drag is a torsion test comparison.
Cf. `ShaFiniteness.Jets.Finish`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

section

variable {A : Obj.{0}} [HIdx A] {K : Type} [Field K]

private lemma rank_add_le (X Y : Op A K Gate) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  refine ((Op.rank_hasSt _).le (X.rank_hasSt.add Y.rank_hasSt)).mpr (.of_le ?_)
  standardize
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  convert rank_add _ _ using 2
  ext; simp

private lemma rank_empty : (0 : Op A K Gate).rank ≤ 0 := by
  refine ((Op.rank_hasSt _).le HasSt.zero).mpr (.of_le ?_)
  standardize
  simp
  rw [Matrix.map_zero _ (by rfl)]
  simp

private lemma rank_gap_mul {X Y : Op A K Gate} (hx : X.Pure) (hy : Y.Pure) :
    (1 - X * Y).rank ≤ (1 - X).rank + (1 - Y).rank := by
  rw [show 1 - X * Y = (1 - X) + X * (1 - Y) by simp [mul_sub]]
  exact (rank_add_le _ _).trans (add_le_add le_rfl (hx.rank_mul_le_right (Op.pure_one.sub hy)))

private lemma rank_gap {ι : Type} (L : List ι) {f : ι → Op A K Gate} (hp : ∀ i, (f i).Pure)
    {ε : ℝ} (h : ∀ i, (1 - f i).rank ≤ ε) :
    (1 - run L f).rank ≤ L.length * ε := by
  induction L with
  | nil => simpa using (rank_empty (A := A) (K := K))
  | cons i L ih =>
    rw [run_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm,add_mul,one_mul]
    exact (rank_gap_mul (hp i) (run_closed Op.pure_one Op.Pure.mul hp)).trans
      (add_le_add (h i) ih)

end

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M)

private lemma ordinary (t : Fin u.cap → u.Γ) :
    ∃ R, Plain D.n W.pool R ∧ Low D.n (tinyV u)
      (run (List.finRange u.cap) (fun i => W.drag F l S (some i) (t i)) - R) := by
  let L := List.finRange u.cap
  let x i := W.drag F l S (some i) (t i)
  let y i := W.bare F i (t i)
  have hL : L.Nodup := List.nodup_finRange _
  have hy i := W.bare_plain F i (t i)
  have py : Plain D.n W.pool (run L y) :=
    run_closed Plain.one Plain.mul
      (fun i => ⟨(hy i).onPort.larger,(hy i).pure,(hy i).rat,(hy i).unit⟩)
  have hε : 0 < tinyV u / u.cap := by money only
  choose p hon hp hr hk eq using fun i => W.drag_protected F l S i (t i) hε
  have e : run L x * run L p = run L y * run L p := by
    rw [← run_mul hL, ← run_mul hL]
    · exact run_congr (fun i _ => eq i)
    · exact fun i j h => (hon i).commute (hp i) (hy j).onPort
        (W.orth_station (by simpa using h))
    · exact fun i j h => (hon i).commute (hp i) (W.drag_on ..)
        (W.orth_station (by simpa using h))
  have hx : (run L x).Rat D.n :=
    run_closed Op.rat_one Op.Rat.mul (fun _ => W.drag_rat ..)
  refine ⟨_,py,_,1 - run L p,1,hx.sub py.rat,
    Op.rat_one.sub (run_closed Op.rat_one Op.Rat.mul hr),Op.rat_one,
    Op.pure_one.sub (run_closed Op.pure_one Op.Pure.mul hp),?_,?_⟩
  · refine (rank_gap L hp hk).trans ?_
    unfold L
    rw [List.length_finRange,mul_div_cancel₀ _ (by money only)]
  · rw [mul_one,mul_sub,mul_one,sub_mul,e,sub_self,sub_zero]

lemma endpoint (σ : D.script.Br) (t : u.Index → u.Γ) :
    EndpointV W F.arch l S σ t
      (W.ride F l S σ (fun i => F.tor i (t i)) F.quiet) := by
  have hp i := F.site_t i (t i)
  refine ⟨W.eligible F l S hp _ _,W.onPool F l S hp _,?_⟩
  obtain ⟨R,r,h⟩ := ordinary W F l S (fun i => t (some i))
  obtain ⟨P,Q,p,q,e⟩ := W.drag_distinguished F l S (t none)
  refine ⟨P,Q*R,p,q.mul r,?_⟩
  rw [final_drag,wheelV,run_cons, ← mul_assoc _ Q, ← e, ← mul_sub,run,List.map_map]
  exact h.mul_left (W.drag_rat ..)

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
