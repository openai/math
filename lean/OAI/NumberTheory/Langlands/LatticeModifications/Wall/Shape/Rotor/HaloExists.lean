module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Hearing
import OAI.NumberTheory.Langlands.LatticeModifications.RecutPost

/-!
# Badge transport at rotation

Existence of the partner badge in the relation Halo. Uses the framed
post recurrence as in Hearing, here on rational tags (Score).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open _root_.CategoryTheory AG Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} (r : S.Rotor) {A : R.Alg} [PerfectRing A R.p]

private lemma partner (i) (x : (S.rationalTags A i).Framed) :
    ∃ y : (r.dst.rationalTags A i).Framed,
      y.data = (r.wheel i).vertex Witt.frob x.data ∧
      (∀ j, y.post (.inl ((r.wheel i).e j)) =
        Gauge.wind R.σ Laurent.frob ((r.wheel i).k j) (x.post (.inl j))) ∧
      ((S.profile i).word.length = 0 → y.close = x.close) := by
  rcases Nat.eq_zero_or_pos (S.profile i).word.length with h|h
  · have absent (j : (S.profile i).Leg) := Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt h)
    obtain ⟨y,d,c,_⟩ := Tags.Framed.exists_framed (D := r.dst.rationalTags A i)
      ((r.wheel i).vertex Witt.frob x.data) x.close
      (fun _ => (S.rationalTags A i).F x.close) rfl
      (fun j => (absent ((r.wheel i).e.symm j)).elim)
      (by
        have e := x.close_eq
        rw [show Fin.last _ = (0 : (S.profile i).Vertex) from Fin.ext h,x.latFrame_zero] at e
        exact e)
    exact ⟨y,d,fun j => (absent j).elim,fun _ => c⟩
  · have d : (r.wheel i).StepData Witt.frob Laurent.frob (S.rationalTags A i)
        (r.dst.rationalTags A i) :=
      { pos := h
        uses := ⟨rfl,rfl,rfl⟩
        uses' := ⟨rfl,rfl,rfl⟩
        leg := fun _ => (map_natCast ..).symm
        aux := fun _ => rfl }
    obtain ⟨y,d,p⟩ := d.hasFrame x
    exact ⟨y,d,p,fun e => (Nat.ne_zero_of_lt h e).elim⟩

private lemma badge_partner (b : Badge S A) :
    ∃ c : Badge r.dst A,
      c.data = (r.matrix ⊤).app b.data ∧
      (∀ i j, c.posts i ((r.wheel i).e j) =
        Gauge.wind R.σ Laurent.frob ((r.wheel i).k j) (b.posts i j)) ∧
      (∀ i, (S.profile i).word.length = 0 → c.g i = b.g i) := by
  choose y d p e using fun i => r.partner i (b.score i)
  obtain ⟨c,h⟩ := (Badge.scoreEquiv r.dst A).surjective y
  change c.score = y at h
  subst y
  refine ⟨c, ?_, ?_, e⟩
  · apply r.dst.full_bijective.1
    funext i
    rw [matrix_full]
    exact d i
  · intro i j
    rw [posts_score,posts_score]
    exact p i j

public theorem halo_exists (b : Badge S A) : ∃ c : Badge r.dst A, r.Halo c b := by
  obtain ⟨c,m,p,e⟩ := r.badge_partner b
  exact ⟨c,m,
    fun i j l => by rw [p,l,Gauge.wind_zero],
    fun i j l => by rw [p,l,Gauge.wind_one]; rfl, e⟩

public theorem halo_preimage (c : Badge r.dst A) : ∃ b : Badge S A, r.Halo c b := by
  obtain ⟨b,m,p,e⟩ := r.symm.badge_partner c
  have wind (i) (j : (S.profile i).Leg) :
      c.posts i ((r.wheel i).e j) =
        Gauge.wind R.σ Laurent.frob ((r.wheel i).k j) (b.posts i j) := by
    have k (a) :
        b.posts i ((r.wheel i).e.symm a) =
          Gauge.wind R.σ Laurent.frob (-(r.wheel i).k ((r.wheel i).e.symm a))
            (c.posts i a) :=
      p i a
    specialize k ((r.wheel i).e j)
    rw [(r.wheel i).e.symm_apply_apply] at k
    rw [k,Gauge.unwind_wind]
  exact ⟨b,
    by rw [m,r.matrix_right],
    fun i j l => by rw [wind,l,Gauge.wind_zero],
    fun i j l => by rw [wind,l,Gauge.wind_one]; rfl,
    fun i h => (e i ((r.wheel i).len.symm.trans h)).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
