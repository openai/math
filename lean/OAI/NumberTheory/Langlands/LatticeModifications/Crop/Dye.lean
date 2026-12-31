module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Pool
import OAI.NumberTheory.Langlands.TitsMap
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.Lab.Pack

/-!
# Packing raw realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open EN Lab

variable {P : Pool} {K : LabelKit} {G : Geo K} {A N M : Lab K}
  {c w d e : ℝ}

def stamp (A N : Lab K) (s t : ℝ) (y : State G M) :=
  (anchor G A s ⊗ₑ anchor G N t) ⊗ₑ y

lemma promote_eq (A N : Lab K) (T : ℝ) (y : State G M) :
    promote A N T y = stamp A N T 0 y := by simp [promote, stamp]

lemma wind_point (G : Geo K) (A N M : Lab K) (c t : ℝ) :
    (wind G A N M c).point t =
      (anchor G A (c*t) ⊗ₑ anchor G N (-c*t)) ⊗ₑ 0 := rfl

lemma blow (A N : Lab K) (c : ℝ) (y : State G M) {t} (ht : 0 ≤ t) :
    (wind G A N M c).dir.ray (stamp A N 0 0 y) t = stamp A N (c*t) (-c*t) y := by
  have hz : (0 : RayBeam (State G M)).dir = 0 :=
    Tits.unique 0 fun s hs => by rw [RayBeam.dir_ray _ hs]; rfl
  rw [wind, stamp, RayBeam.dir_ray_tens _ _ _ _ ht, hz, Tits.zero_ray,
    anchor_zero, anchor_zero, zero_tens_zero, RayBeam.dir_ray _ ht]
  rfl

variable {L : LabelKit} {H : Geo L}
  {i : Ink P G} {j : Ink P H} {B O R : Lab L}
  {f : P.X → State G M}
  {u : P.X → State G ((A.prod N).prod M)}

/-- Isometric change of hardware. For payload extensions by spectators
depending on height, allow the isometry to depend on height. -/
lemma Dyed.map (h : Dyed i c w e f u) {g : P.X → State H R}
    (F : ℝ → State G ((A.prod N).prod M) → State H ((B.prod O).prod R))
    (hF : ∀ s, Isometry (F s))
    (hs : ∀ x s t, F (P.H x) (stamp A N s t (f x)) = stamp B O s t (g x))
    (hb : j.bright (fun x => F (P.H x) (u x))) :
    Dyed j c w e g (fun x => F (P.H x) (u x)) := by
  let v := wind G A N M c
  let z := wind H B O R c
  have dir x : z.dir = titsMap (F (P.H x)) v.dir :=
    Tits.unique (F (P.H x) (stamp A N 0 0 (f x))) fun t ht => by
      rw [titsMap_ray (hF _), blow _ _ _ _ ht, hs, hs, blow _ _ _ _ ht]
  have move x {a b d} (m : Matched v w d a b) :
      Matched z w d (F (P.H x) a) (F (P.H x) b) :=
    ⟨by rw [(hF _).dist_eq]; exact m.sq,
     by rw [dir x,titsMap_busemann (hF _)]; exact m.buse⟩
  refine ⟨hb, ?_, ?_⟩
  · intro x hx
    rw [dir x,titsMap_ray (hF _), promote_eq, ← hs, ← promote_eq]
    exact move x (h.heat hx)
  · intro t x y ht
    rw [(P.tiny_level ht).2.2]
    exact move x (h.tiny ht)

lemma Dye.gate {D : Lab K} (h : Dye i c w e f) (g : Gate M D) :
    Dye i c w e (fun x => push g (f x)) := by
  obtain ⟨A,N,u,h⟩ := h
  exact ⟨A,N,_, h.map (fun _ => push ((Gate.refl (A.prod N)).prod g))
    (fun _ => .of_dist_eq (dist_push _))
    (fun _ _ _ => by rw [stamp, push_prod, push_refl]; rfl)
    (i.gate _ h.bright)⟩

lemma Dye.tens {D : Lab K} (h : Dye i c w e f) (b : ℝ → State G D)
    (hb : i.bright (fun x => b (P.H x))) :
    Dye i c w e (fun x => f x ⊗ₑ b (P.H x)) := by
  obtain ⟨A,N,u,h⟩ := h
  exact ⟨A,N,_, h.map (fun s y => push (.assoc ..) (y ⊗ₑ b s))
    (fun _ => .of_dist_eq fun _ _ => by rw [dist_push, dist_tens_tens_right])
    (fun _ _ _ => by rw [stamp, push_assoc]; rfl)
    (i.gate _ (i.pair h.bright hb))⟩

lemma Dye.tens_left {D : Lab K} (h : Dye i c w e f) (b : ℝ → State G D)
    (hb : i.bright (fun x => b (P.H x))) :
    Dye i c w e (fun x => b (P.H x) ⊗ₑ f x) := by
  simpa only [push_swap] using (h.tens b hb).gate (.swap ..)

def Ink.pull (j : Ink P H) (F : KitFun K L) : Ink P (H.pull F) where
  bright u := j.bright (fun x => repeated (u x))
  congr h := j.congr (fun x hx => congrArg repeated (h x hx))
  beam {D} b :=
    j.beam (A := F D) {
      point := fun t => repeated (b.point t)
      variance := b.variance
      start := by rw [b.start]; rfl
      ray := b.ray }
  gate g := j.gate (F.gate g)
  pair a b := j.gate (F.mul ..) (j.pair a b)

lemma Dye.repeated {F : KitFun K L} {g : P.X → State (H.pull F) M}
    (h : Dye (j.pull F) c w e g) :
    Dye j c w e (fun x => EN.repeated (g x)) := by
  obtain ⟨A,N,u,h⟩ := h
  let a := F.mul A N
  let b := F.mul (A.prod N) M
  refine ⟨F A, F N, _, h.map
    (fun _ y => push (a.symm.prod (.refl _)) (push b.symm (EN.repeated y)))
    (fun _ => .of_dist_eq fun _ _ => by rw [dist_push, dist_push, dist_repeated])
    ?_ (j.gate _ (j.gate _ h.bright))⟩
  intro x s t
  simp only [stamp,b,a,repeated_tens,repeated_anchor,push_symm_push,push_prod,push_refl]

lemma Ink.zero (i : Ink P G) (A : Lab K) : i.bright (fun _ => (0 : State G A)) :=
  i.beam 0

variable {ι : Type} [Fintype ι] {a n m : ι → Lab K}

lemma Ink.pi (i : Ink P G) (p : Parts A a) (f : P.X → ∀ j, State G (a j))
    (hf : ∀ j, i.bright (fun x => f x j)) :
    i.bright (fun x => tensPi p (f x)) := by
  classical
  exact tensPi_induct p (fun _ _ g => i.bright (fun x => g G (f x))) (i.zero _)
    (fun j _ _ _ _ h => i.pair (hf j) h)
    (fun _ _ _ h => i.gate _ h)

lemma Matched.pi (p : Parts A a) (v : ∀ j, RayBeam (State G (a j))) (b : ι → ℝ)
    (x y : ∀ j, State G (a j))
    (h : ∀ j, Matched (v j) (b j) d (x j) (y j)) :
    Matched (RayBeam.pi p v) (∑ j, b j) d (tensPi p x) (tensPi p y) where
  sq := by
    rw [dist_tensPi, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (h j).sq
  buse := by
    rw [RayBeam.dir_busemann_pi, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => (h j).buse)

private lemma beam_ext {x y : RayBeam (State G A)} (h : x.point = y.point) : x = y := by
  have g : x.variance = y.variance := by rw [x.variance_eq,y.variance_eq,h]
  cases x; cases y; congr

lemma Dyed.pi (p : Parts A a) (q : Parts N n) (r : Parts M m)
    (b : ι → ℝ) (y : P.X → ∀ j, State G (m j))
    (z : P.X → ∀ j, State G (((a j).prod (n j)).prod (m j)))
    (h : ∀ j, Dyed i c (b j) e (fun x => y x j) (fun x => z x j)) :
    Dyed i c (∑ j, b j) e (fun x => tensPi r (y x))
      (fun x => tensPi ((p.prod q).prod r) (z x)) := by
  let v j := wind G (a j) (n j) (m j) c
  have ew : wind G A N M c = RayBeam.pi ((p.prod q).prod r) v := by
    apply beam_ext
    funext t
    simp only [v, RayBeam.pi, wind_point, tensPi_prod, tensPi_anchor, tensPi_zero]
  refine ⟨i.pi _ z (fun j => (h j).bright), ?_, ?_⟩
  · intro x hx
    have ep (s) : promote A N s (tensPi r (y x)) =
        tensPi ((p.prod q).prod r) (fun j => promote _ _ s (y x j)) := by
      simp only [promote, tensPi_prod, tensPi_anchor, tensPi_zero]
    rw [ew, RayBeam.dir_ray_pi _ _ _ (P.pos hx).le, ep]
    exact Matched.pi _ _ _ _ _ fun j => (h j).heat hx
  · intro t x x' ht
    rw [ew]
    exact Matched.pi _ _ _ _ _ fun j => (h j).tiny ht

lemma Dye.pi (r : Parts M m)
    (b : ι → ℝ) (y : P.X → ∀ j, State G (m j))
    (h : ∀ j, Dye i c (b j) e (fun x => y x j)) :
    Dye i c (∑ j, b j) e (fun x => tensPi r (y x)) := by
  choose a n z hz using h
  exact ⟨_, _, _, Dyed.pi (.pack a) (.pack n) r b y (fun x j => z j x) hz⟩

lemma Dye.mono (h : Dye i c w e f) {w' e' : ℝ}
    (h₂ : w*e^2 ≤ w'*e'^2) (h₁ : w*e ≤ w'*e') :
    Dye i c w' e' f := by
  obtain ⟨A,N,u,h⟩ := h
  let v := wind G A N M c
  have adj {s x y} (hs : 0 ≤ s) (a : Matched v w (e*s) x y) :
      Matched v w' (e'*s) x y :=
    ⟨a.sq.trans <| by
        rw [mul_pow,mul_pow e', ← mul_assoc, ← mul_assoc]
        gcongr,
      a.buse.trans <| by rw [← mul_assoc, ← mul_assoc]; gcongr⟩
  refine ⟨A,N,u,h.bright, fun hx => adj (P.pos hx).le (h.heat hx), fun {t x y} ht => ?_⟩
  rw [mul_assoc]
  exact adj (mul_nonneg (P.pos (P.tiny_level ht).1).le (P.tiny_range ht).1)
    (by rw [← mul_assoc]; exact h.tiny ht)

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
