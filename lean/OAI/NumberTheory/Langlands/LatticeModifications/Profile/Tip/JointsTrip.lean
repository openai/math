module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Cold

/-!
# Joining matrices gives equality of trips
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

open Exchange

variable {n : ℕ} {E : Type} {P : Profile n E}
  {t : P.Tip} {a : TipData n E}

lemma keeps_induction (t : P.Tip) {p : P.Vertex → Prop} (z : p 0)
    (one : ∀ j : P.Leg, t.Cool j → p j.castSucc → p j.succ)
    (two : ∀ a (h : t.info = some a), p (t.fst h).castSucc → p (t.snd h).succ)
    (j : P.Vertex) (k : t.Keeps j) : p j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
  cases j using Fin.cases with
  | zero => exact z
  | succ i =>
    induction i using t.cool_induction with
    | fst a h => exact (k a h rfl).elim
    | snd a h =>
      refine two a h (ih _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) ?_)
      rw [t.keeps_some h]
      exact Nat.ne_of_lt (Nat.lt_succ_self _)
    | rest i c =>
      exact one i c (ih _ (Nat.lt_succ_self _) c.keeps)

/-- Exclude vertex after swap (so can compare travel itself). -/
def Wind (t : P.Tip) (j : ℕ) := ∀ a, t.info = some a → j ≠ a.pre.length+2

lemma wind_left (h : t.info = some a) : t.Wind (t.fst h) := by
  simp [Wind,h,fst]

variable {R : Type} [CommRing R]
  {x : P.VertexData R} {y : t.dst.VertexData R}
  {z : P.Panel → Rˣ} {w : t.dst.Panel → Rˣ}
  (J : t.Joins (fun i => (z i).val) x y)
  (eq : ∀ k, z k = w (t.panel k))

lemma travel_step (x : P.VertexData R) (z : P.Panel → Rˣ) (j : P.Leg) :
    x.travel z j.succ = x.travel z j.castSucc * x.beam j.castSucc *
      (P.word.get j).diag (z (.inl j)) := by
  rw [VertexData.travel_succ,VertexData.beam_cast,mul_assoc]
  rfl

lemma travel_two (x : P.VertexData R) (z : P.Panel → Rˣ) (h : t.info = some a) :
    let i := t.fst h
    let j := t.snd h
    x.travel z j.succ = x.travel z i.castSucc * x.before (.inl i) *
      (a.x.diag (z (.inl i)) * x.before (.inl j) * a.y.diag (z (.inl j))) := by
  dsimp only
  rw [travel_step,VertexData.beam_cast, show (t.snd h).castSucc = (t.fst h).succ from rfl,
    travel_step,VertexData.beam_cast,t.word_fst h,t.word_snd h]
  simp only [mul_assoc]

include J eq in
private lemma two (h : t.info = some a)
    (before : x.travel z (t.fst h).castSucc = y.travel w (t.vertex (t.fst h).castSucc)) :
    let j := (t.snd h).succ
    x.travel z j * x.beam j = y.travel w (t.vertex j) * y.beam (t.vertex j) := by
  dsimp only
  let d := t.square h x y

  have hd := Square.valid_unit_iff.mp (J.valid h)
  rw [travel_two x z h,
      show x.before (.inl (t.snd h)) = d.g from rfl]
  rw [hd]
  have zz (i) : z (.inl i) = w (.inl (t.leg i)) := eq _
  rw [zz,zz,leg_fst,leg_snd,before,
      show t.vertex (t.snd h).succ = (t.symm.snd (t.symm_some h)).succ from rfl,
      travel_two y w (t.symm_some h)]
  simp only [square,mul_assoc,mul_inv_cancel_left,inv_mul_cancel,mul_one]
  rfl

include J eq

lemma Joins.travel (j : P.Vertex) (k : t.Keeps j) :
    (t.Wind j → x.travel z j = y.travel w (t.vertex j)) ∧
    (t.Cool j → x.travel z j * x.beam j = y.travel w (t.vertex j) * y.beam (t.vertex j)) := by
  revert j
  refine t.keeps_induction ?_ ?_ ?_
  · rw [vertex_zero, VertexData.travel_zero, VertexData.travel_zero, one_mul, one_mul]
    exact ⟨fun _ => rfl, fun c => J.cold _ fun a h =>
      ⟨(c a h).1, Nat.zero_ne_add_one _, Nat.zero_ne_add_one _⟩⟩
  · intro i c ih
    have e : x.travel z i.succ = y.travel w (t.vertex i.succ) := by
      rw [c.dst,travel_step,travel_step,ih.2 c,c.src,eq,word_leg]
      rfl
    rw [e]
    exact ⟨fun _ => rfl, fun c' => congrArg (_ * ·) (J.cold _ fun a h =>
      ⟨(c' a h).1,(c' a h).2,fun e => (c a h).2 (Nat.succ.inj e)⟩)⟩
  · intro a h ih
    exact ⟨fun hw => (hw a h rfl).elim, fun _ => two J eq h (ih.1 (wind_left h))⟩

lemma Joins.trip : x.trip z = y.trip w := by
  have c : t.Cool P.word.length := by
    intro a h
    rw [t.src h]
    simp only [List.length_append,List.length_cons]
    omega
  have e := (J.travel eq (Fin.last _) t.keeps_last).2 c
  rw [vertex_last,VertexData.beam_last,VertexData.beam_last] at e
  exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip
