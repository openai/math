module
public import OAI.NumberTheory.RankCircuits.Dynamo.Power.Steps
public import OAI.NumberTheory.RankCircuits.Dynamo.Power.Soft
public import OAI.NumberTheory.RankCircuits.Dynamo.Power.Spread
public import OAI.NumberTheory.RankCircuits.Harp.Instrument
public import OAI.NumberTheory.RankCircuits.Flags.Prox

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
namespace Power
set_option autoImplicit false
variable {g : Scale} {A : Arena g}
variable {V : A.Obj}

open Harp Dynamo

namespace Steps

variable {I : NSA.Obj.{3}} {b : g.R}

private theorem sq_d {X Y : V.Pt} (x : X.box b) (y : Y.box b) :
    X.d Y ^ 2 ≤ 4*b^2*V.mass := by
  cash [X.d_le Y,x.norm_sq,y.norm_sq,X.norm-Y.norm]

private theorem square_step (x y a : V.Pt) {t : g.R} (h : 0 ≤ t) :
    (x.seg a (min t 1)).d y ^ 2 ≤
    x.d y ^ 2 + t*(y.d a ^ 2 - x.d a ^ 2) + x.d a ^ 2 * t^2 := by
  rw [y.d_comm a]
  rcases le_total t 1 with p|p
  · rw [min_eq_left p]; cash [x.d_seg_sq a y h p]
  · rw [min_eq_right p,Pt.seg_one]; cash [mul_nonneg (sq_nonneg (x.d a)) (show 0 ≤ t^2-t by cash)]

theorem square {a : I → V.Pt} (l : Richly a) (p : ∀ i, (a i).box b) :
    Steps b (fun i y => y.d (a i)^2) := by
  refine ⟨4*b^2*V.mass, by cash,?_⟩
  intro J u h t k r x m
  refine ⟨fun j => ⟨_,(x j).2.seg (p (u j)) (min (t j) 1)⟩,by rich,?_⟩
  intro j y _
  exact (square_step _ _ _ (r j)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sq_d (x j).2 (p _)) (sq_nonneg _)))

theorem fidelity {w : I → Weights} {x : I → Pin → V.Pt}
    (h : Petit w) (l : ∀ p, Richly (fun i => x i p))
    (p : ∀ i u, (x i u).box b) :
    Steps b (fun i => fid (w i) (x i)) := by
  have s (u) := square (l u) (fun i => p i u)
  unfold fid Weights.E
  simp only [div_eq_inv_mul]
  refine scale (add (add ?_ ?_) ?_) (by rich) (fun _ => by positivity)
  · exact (s .a).scale (c:=fun i => g.res' (w i).a (by trop)) (by rich)
      (fun _ => by unfold Scale.res'; rtrop)
  · exact (s .b).scale (c:=fun i => g.res' (w i).b (by trop)) (by rich)
      (fun _ => by unfold Scale.res'; rtrop)
  · exact (s .c).scale (c:=fun i => g.res' (w i).c (by trop)) (by rich)
      (fun _ => by unfold Scale.res'; rtrop)

theorem letter {e : I → V.Aut} {a : I → g.R} (p : 0 ≤ b)
    (he : Petit e) (ha : Petit a) :
    Steps b (fun i y => (e i y).owe y (a i)) := by
  refine ⟨V.mass,by cash,?_⟩
  intro J u h t k r x m
  refine ⟨fun j => ⟨_,strike_box (a (u j)) (t j) (x j).1 p (e (u j))⟩,by rich,?_⟩
  intro j y h
  exact (strike_bound _ _ _ _ h _ (r j)).trans_eq (by ring)

theorem play {E : EC.Env} {D : I → Instrument E V} {u : I → Note E}
    (h : Petit D) (l : Petit u) (p : 0 ≤ b) :
    Steps b (fun i y => (D i).note (u i) y) := by
  simp only [Instrument.jingles,Loss.owe_apply]
  exact letter p (by rich) (by rich)

theorem loss [A.BoxStock] [Nonempty I]
    {E : EC.Env} {D : I → Instrument E V} {μ : I → Mix g (Note E)}
    (h : Petit D) (l : Petit μ) (p : 0 ≤ b) :
    Steps b (fun i y => (D i).loss (μ i) y) := by
  obtain ⟨n,q,s,u,c,lu,lc,d,eq⟩ := Mix.expand (probeNote 0 (std true)) l
  let f (i : I ×ᵢ HFin n) (y : V.Pt) :=
    c (ifst i) (isnd i) * (D (ifst i)).note (u (ifst i) (isnd i)) y
  have e i y : (D i).loss (μ i) y = Scale.sum (fun j => f (ipair i j) y) := by
    change (μ i).eval (fun v => (D i).note v y) = _
    rw [eq i _ (by rich)]
    simp [f]
  simp only [e]
  apply sum q _ (by unfold f; rich) p
  exact scale (play (by rich) (by rich) p) (by rich) (fun _ => d _ _)

end Steps

/-- Instrument prox (slim positive letter mixture) preserves rich plots. -/
theorem rich_prox [A.BoxCompact] {I : NSA.Obj.{3}}
    {E : EC.Env} {D : I → Instrument E V} {μ : I → Mix g (Note E)}
    {w : I → Weights} {x : I → Pin → V.Pt}
    (h : Petit D) (l : Petit μ) (k : Petit w)
    (r : ∀ p, Richly (fun i => x i p)) :
    Richly (fun i => ((D i).loss (μ i)).prox (w i) (x i)) := by
  by_cases n : Nonempty I
  swap
  · rw [show (fun i => ((D i).loss (μ i)).prox (w i) (x i)) = fun _ => 0
      from funext fun i => (n ⟨i⟩).elim]
    rich
  choose b p e using fun u => Pt.bounded_large (by legal) (r u).legal
  have q : 0 ≤ max (max (b .a) (b .b)) (b .c) := le_max_of_le_right (p _)
  have g i u : (x i u).box (max (max (b .a) (b .b)) (b .c)) :=
    (e u i).mono (by cases u <;> simp)
  refine ((Steps.loss h l q).add (Steps.fidelity k r g)).minimize q _
    (fun i => (Loss.stable _ _).box _ (g i)) ?_
  intro i z _
  rw [z.d_comm]
  exact Loss.gap ..

end Power
end OAI.NumberTheory.RankCircuits.Arena
