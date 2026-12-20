module
public import OAI.NumberTheory.RankCircuits.Pas.Rhythm.Halo
public import OAI.NumberTheory.RankCircuits.Pas.Rhythm.Ker
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Truncate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open EC
open Igneous.Freeze.Keys (Pad pad)

variable {E : Env} (J : Job E) {p : Nat.Primes}

def inflect (y : Labels E) (x : ℤ) (t : Pad J) : Labels E :=
  fun i => x • y i + (t i).up

lemma InKey.inflect {J} {y} (hy : InKey (E:=E) J y) (x t) :
    InKey J (inflect J y x t) := by
  intro i; rw [Pas.inflect,map_add,map_zsmul,(t i).pr_up]
  exact (E.level _).add_mem ((E.level _).zsmul_mem (hy i) _) (E.grid_level _ (t i).prop)

lemma InKey.main {J} {y} (hy : InKey (E:=E) J y) (i) : pr (y i) ∈ J.main :=
  E.level_mono J.d_dvd (hy i)

def cameo (c : ℕ) (y : Labels E) (x : ℤ) (t : Pad J)
    (r : Igneous.Freeze.Keys.Board J) : J.K :=
  ∏ i, J.normGate c (inflect J y x t i) (pad J r i)


lemma cameo_eq (c : ℕ) (y : Labels E) (x : ℤ) (t : Pad J) (r) :
    cameo J c y x t r =
      Igneous.Freeze.Keys.mark J c (inflect J y x t) r /
      Igneous.Freeze.Keys.mark J c (inflect J y x t) 0 :=
  Finset.prod_div_distrib ..

lemma cameo_unit (c : ℕ) {y} (hy : InKey J y) (hp : J.Test p)
    (x : ℤ) (t : Pad J) (w : FinEmb J.K p) (r) :
    ‖w (cameo J c y x t r)‖ = 1 := by
  rw [cameo,map_prod,norm_prod]
  exact Finset.prod_eq_one (fun i _ => J.normGate_unit hp w _ ((hy.inflect x t).main i) _)

def song (c : ℕ) (y : Labels E) (w : FinEmb J.K p) (t : Pad J) (x : ℤ)
    (r : Igneous.Freeze.Keys.Board J) : J.K :=
  cameo J c y (countD E p * x) (t + x • correction J y w) r /
    cameo J c y 0 t r

variable {J} {c : ℕ} {y : Labels E}

lemma song_unit (hy : InKey J y) (hp : J.Test p) (w : FinEmb J.K p) (t x r) :
    ‖w (song J c y w t x r)‖ = 1 := by
  rw [song,map_div₀,norm_div,cameo_unit J c hy hp,cameo_unit J c hy hp,div_one]


lemma song_ratio (hc : c ∣ J.d) (hy : InKey J y) (w : FinEmb J.K p) (t x r) :
    song J c y w t x r =
      ∏ i, (J.normGate c
        (x • inflect J y (countD E p) (correction J y w) i + (t i).up) (pad J r i) /
        J.normGate c ((t i).up) (pad J r i)) := by
  rw [song,cameo,cameo, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ => congrArg₂ _ ?_ ?_)
  · refine J.normGate_congr hc ((hy.inflect _ _).main i) ?_ _
    simp only [inflect,map_add,map_zsmul,Grid.pr_up,Pi.add_apply,Pi.smul_apply,
      AddSubgroup.coe_add, AddSubgroup.coe_zsmul]
    rw [smul_add,smul_smul,mul_comm x (countD E p)]
    abel
  · simp [inflect]

private lemma w_nonarch (w : FinEmb J.K p) :
    IsNonarchimedean (Place.fin ⟨p,w⟩).abs := by
  intro x y
  change ‖w (x+y)‖ ≤ max ‖w x‖ ‖w y‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..

lemma Cycle.song_bound (h : Cycle J p) (hc : c ∣ J.d) (hy : InKey J y)
    (w : FinEmb J.K p) (t r) :
    MBound (Place.fin ⟨p,w⟩).abs (p.val : ℝ)⁻¹ 1
      (fun x => song J c y w t x r) := by
  simp only [song_ratio hc hy]
  apply MBound.prod (w_nonarch w) (by positivity)

  intro i d x
  rw [one_mul]
  refine J.normGate_difference hc h.test w ((hy.inflect _ _).main i) ?_ ?_ _ _ _
  · rw [(t i).pr_up]; exact J.grid_main _
  rw [inflect,map_add,map_zsmul,Grid.pr_up]
  exact h.lag_small w (hy i)


variable (J)
def clipSong (c : ℕ) (y : Labels E) (w : FinEmb J.K p) (t : Pad J) (d : ℕ) (x : ℤ)
    (r : Igneous.Freeze.Keys.Board J) : J.K :=
  truncateM d (fun i => song J c y w t i r) x

lemma clipMahler (c : ℕ) (y : Labels E) (w : FinEmb J.K p) (t : Pad J) (d : ℕ) :
    IsMahler d (clipSong J c y w t d) := by
  funext x r
  let q := Pi.evalAddMonoidHom (fun _ : Igneous.Freeze.Keys.Board J => J.K) r
  change q _ = 0
  rw [← diff_iter_map]
  exact congrFun (isMahler_truncateM d (fun i => song J c y w t i r)) x

variable {J}

lemma Cycle.clip_price (h : Cycle J p) (hc : c ∣ J.d) (hy : InKey J y)
    (w : FinEmb J.K p) (t d x r) :
    ‖w (clipSong J c y w t d x r - song J c y w t x r)‖ ≤ (p.val : ℝ)⁻¹ ^ d :=
  (h.song_bound hc hy w t r).truncate (w_nonarch w) d x

end OAI.NumberTheory.RankCircuits.Pas
