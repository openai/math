module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Recipe
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Scatter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Knife

open Real

variable {K : Type} [Field K] {G : Game K} [G.Live]
         {d : Knife} {x y : G.Signal} {p : ℝ}

private def n (p : ℝ) := ⌈exp (4*p)⌉₊

private lemma count (hp : 32 ≤ p) : 2*(n p:ℝ) ≤ exp (5*p) := by
  have h : 4*exp (4*p) ≤ exp (5*p) := by lcash
  lcash unfold [n]

private lemma card (hp : 32 ≤ p) : (board (n p)).card ≤ exp (5*p) := by
  rw [board,Int.card_Ico]
  cash [count hp,Int.toNat_of_nonneg (show 0 ≤ (n p:ℤ)- -(n p:ℤ) by omega)]

private lemma reach (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta) :
    d.g (-(n p:ℤ)) < exp (-32*(2*p)) ∧ exp (32*(100*p)) < d.g (n p) := by
  have h : 32*(100*p) < (n p)*(d.eta/8) := by
    lcash unfold [n]
  constructor <;> apply exp_lt_exp.mpr <;> cash

private lemma makeRange (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta)
    (hx : Integer (32*(2*p)) x) (l : Line) :
    G.Get (90*p) (fun U =>
      ∃ f : ℤ → G.Signal, (∀ k, Integer (65*(100*p)) (f k)) ∧
        ∀ w ∈ U, w.Slope l (exp (-32*(2*p))) x →
          d.Range (n p) l (w.e x) (fun k => w.e (f k))) := by
  have hn : 0 < n p := by unfold n; positivity
  have hg : 1 ≤ 100*p := by cash
  have hx' : Integer (100*p) x := hx.mono (by cash)
  refine ((G.bin hg hx' l d.g d.g_mono.monotone (-(n p:ℤ)) (n p) (by omega)
    (by lcash [count hp])).both (Game.Live.compact (G := G) hg hx' (-l))
      (by cash) (by cash)).map ?_
  rintro U ⟨⟨f,sum,off,size,box⟩,up⟩
  refine ⟨f,size,fun w hw low =>
    ⟨fun _ => w.pos _,fun _ => w.root _,?_,?_,?_⟩⟩
  · exact box w hw _ _ (reach hp hd).1 (by rw [neg_neg]; exact (reach hp hd).2)
      low (up w hw)
  · exact fun k hk => by rw [off k hk,map_zero]
  · rw [← map_sum]; exact congrArg _ sum

private lemma calls (hp : 32 ≤ p)
    (u v : Bool) {f g : ℤ → G.Signal}
    (hf : ∀ k, Integer (65*(100*p)) (f k))
    (hg : ∀ k, Integer (65*(100*p)) (g k))
    (d : Knife) :
    G.Get (1000*p) (fun U =>
      ∀ k ∈ board (n p), ∀ j ∈ board (n p),
        ∃ z, Integer (32*(20000*p)) z ∧
          ∀ w ∈ U, w.Take (line u v) (d.threshold k j) (f k * g j) z) :=
  Game.Get.batchOn (fun k _ => Game.Get.batchOn (fun j _ =>
    G.take_int (show 1 ≤ 20000*p by cash) (((hf k).mul (hg j)).mono (by cash)) _ _)
    (2000*p) (by lcash [card hp]))
    _ (by lcash [card hp])

/-- Selector, as a game task. -/
theorem small (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta)
    (hx : Integer p x) (hy : Integer p y) :
    G.Get p (fun U =>
      ∃ z : G.Signal, Integer (1000000*p) z ∧
        ∀ w ∈ U, d.Cuts (w.e x) (w.e y) (w.e z)) := by
  have h2 : 1 ≤ 2*p := by cash
  refine (G.scatter h2 (hx.mono (by cash)) (Line.base spindle)).bind (by cash) ?_
  rintro Ux ⟨X,sx,wx,cx⟩
  refine (Game.Get.pair (fun u =>
    G.scatter h2 (hy.mono (by cash)) (north u).other)).bind (by cash) ?_
  intro Uy h
  choose Y sy wy cy using h
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    makeRange hp hd (wx u) (line u v)))).bind (by cash) ?_
  intro Uf h
  choose f wf cf using h
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    makeRange hp hd (wy u v) (-line u v)))).bind (by cash) ?_
  intro Ug h
  choose g wg cg using h
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    calls hp u v (wf u v) (wg u v) d))).use (by cash) ?_
  intro U h ug uf uy ux
  choose! z wz cz using h
  refine ⟨∑ u, ∑ v, ∑ k ∈ board (n p), ∑ j ∈ board (n p), z u v k j, ?_,?_⟩
  · exact (Integer.sum_bool (fun u => Integer.sum_bool (fun v =>
      Integer.sum (fun k hk =>
        Integer.sum (fun j hj => wz u v k hk j hj) (700000*p) (by lcash only [hp,card hp]))
        (800000*p) (by lcash only [hp,card hp])))).mono (by cash only [hp])
  intro w hw
  let w' : d.Prep (n p) (w.e x) (w.e y) :=
    { X := fun u => w.e (X u)
      Y := fun u v => w.e (Y u v)
      F := fun u v k => w.e (f u v k)
      G := fun u v k => w.e (g u v k)
      xs := ⟨fun u => (cx w (ux hw) u).1, by rw [← map_sum,sx]⟩
      ys := fun u => ⟨fun v => (cy u w (uy hw) v).1, by rw [← map_sum,sy]⟩
      xb := fun u v => cf u v w (uf hw)
        ((cx w (ux hw) u).2.fork ((north u).fork_meet v))
      yb := fun u v => cg u v w (ug hw)
        ((cy u w (uy hw) v).2.fork ((north u).fork_away v)) }
  simp only [map_sum]
  refine w'.cuts (w.pos x) (w.pos y) (fun u v k j => w.e (z u v k j)) ?_
  intro u v k hk j hj
  have := cz u v k hk j hj w hw
  unfold Watch.Take at this
  rw [map_mul] at this
  exact this

end Knife
end OAI.NumberTheory.RankCircuits.Sharp
