module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Tandem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Tandem
open Bin

variable {t : Flight K L} {C : Carpet K s} {D : Carpet L s}
    (P : Tandem t C D)

/-- The quadratic coefficient (times `x`) or cubic coefficient
(times `u` times `x^2`). -/
def tail (x : C.grid) : C.grid :=
  if t.d = 2 then x else P.reserve.times x x

def round (x : C.grid) : C.grid :=
  x + P.down.clip.times (P.tail x) x

lemma χ_round (x : C.grid) : P.down.χ (P.round x) = P.down.χ x := by
  rw [round,Surface.χ_add,Surface.χ_times,mul_one]

@[fun_prop] lemma continuous_tail : Continuous P.tail := by
  unfold tail; split <;> fun_prop

@[fun_prop] lemma continuous_round : Continuous P.round := by unfold round; fun_prop

lemma tilt_round : Tilt (pitch s) P.round (fun x => x) := by
  have ht : ∃ f, Tilt (pitch s) P.tail f := by
    unfold tail; split
    · exact ⟨_, .ident⟩
    · exact ⟨_, P.reserve.tilt .ident .ident⟩
  obtain ⟨_, h⟩ := ht
  exact (Tilt.ident.add (P.down.clip.tilt h .ident)).change_linear fun _ => add_zero _

private def corridor {M : Type} [Field M] [NumberField M]
    (d : ℕ) (m : Bin M s) (x : Mat M s) : Mat M s :=
  1 + (x + (if d = 2 then x else m • (x*x)) * x)

private lemma raw_tail (x : C.grid) :
    P.down.u.val • (P.tail x).val =
      let y := P.down.u.val • x.val
      if t.d = 2 then y else diag s (t.N P.rod.e) • (y*y) := by
  dsimp only
  rw [tail]; split
  · rfl
  rw [Carpet.Clip.val_times, mul_smul, smul_mul_assoc, mul_smul_comm]
  exact smul_comm ..

private lemma mat_round (x : C.grid) :
    GL2.mat (P.down.row (P.round x)) =
      corridor t.d (diag s (t.N P.rod.e)) (P.down.u.val • x.val) := by
  have h := P.raw_tail x
  dsimp only at h
  rw [corridor, ← h, smul_mul_assoc, mul_smul_comm, Surface.mat_row, round]
  simp only [AddSubgroup.coe_add, Carpet.Clip.val_times, smul_add]

private lemma map_corridor (f : K →+* L) (d : ℕ) (m : Bin K s) (x : Mat K s) :
    mapM s f (corridor d m x) = corridor d (map s f m) (mapM s f x) := by
  unfold corridor; split
  · rw [map_add, map_one, map_add, map_mul]
  · rw [map_add, map_one, map_add, map_mul, mapM_smul, map_mul]

private lemma fire (a b : Bin L s) (x : Mat L s) :
    (1+a • x)*(1+b • x) = 1 + ((a+b) • x + (a*b) • (x*x)) := by
  rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm,
    add_smul, mul_smul, add_assoc, add_assoc]

private lemma burn (a p c : Bin L s) (x : Mat L s) :
    (1+(a • x + p • (x*x)))*(1+c • x) =
      1 + ((a+c) • x + ((p+a*c) • (x*x) + ((p*c) • (x*x)) * x)) := by
  rw [mul_add,mul_one,add_mul,one_mul,add_mul,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm]
  simp only [add_smul,mul_smul]
  abel

private lemma sweep (x : Mat L s) (hx : mapM s t.job x = x) :
    bfold (mapM s t.job) t.d (1+diag s P.rod.e • x) =
      corridor t.d (diag s (t.i (t.N P.rod.e))) x := by
  have step (z : L) :
      mapM s t.job (1+diag s z • x) = 1+diag s (t.job z) • x := by
    rw [map_add,map_one,mapM_smul,map_diag,hx]
  rcases P.rod.shape with ⟨hd,h,hp,_⟩|⟨hd,h,hp,_⟩
  · rw [hd,bfold_succ,bfold_one,Function.iterate_one,step,fire,
      ← map_add,h,map_one,← map_mul,hp,map_one,one_smul,one_smul,corridor,ite_eq_left rfl]
  · have hn : t.i (t.N P.rod.e) =
        P.rod.e * t.job P.rod.e * t.job (t.job P.rod.e) := by
      rw [t.i_N,hd,Finset.prod_range_succ,Finset.prod_range_succ,
        Finset.prod_range_succ,Finset.prod_range_zero,one_mul]
      rfl
    rw [hd,bfold_succ,bfold_succ,bfold_one]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, step]
    rw [fire,burn,corridor,hn,ite_eq_right (by decide)]
    simp only [← map_add, ← map_mul, h, hp, map_one, map_zero, one_smul, zero_smul, zero_add]

lemma sweep_row (x : C.grid) :
    bfold (GL2.map (map s t.job)) t.d (P.up.row (P.stitch x)) =
      GL2.map (map s t.i) (P.down.row (P.round x)) := by
  apply GL2.mat_injective
  rw [map_bfold GL2.mat (mat_map t.job), mat_map,
    P.mat_round, map_corridor, map_diag, ← P.sweep _ (mapM_fix _),
    Surface.mat_row, P.val_stitch, mapM_smul, P.scale, smul_comm]

lemma cast (x : C.grid) :
    t.castUp (P.up.aim (P.stitch x)) = t.castDown (P.down.aim (P.round x)) := by
  simp only [Surface.aim, Surface.chart, map_mul, map_inv]
  rw [mul_assoc,t.castUp_mul,map_inv, Bin.map_postG, P.shift_fixed, t.castDown_mul,
    mul_inv_cancel_right, mul_inv_cancel_left]
  rw [Flight.castUp, Flight.castDown,
    ← map_bfold Bin.postG (fun g => (Bin.map_postG g t.job).symm),
    P.sweep_row, Bin.map_postG]

end Tandem

end Pad

end OAI.NumberTheory.RankCircuits.LT
