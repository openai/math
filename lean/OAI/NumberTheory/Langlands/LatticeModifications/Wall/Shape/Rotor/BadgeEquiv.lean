module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.HaloExists
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Mild.HaloUnique
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Hearing

/-!
# Badge bijection at a mild rotation

Existence, uniqueness on either side, and structural compatibilities
of badge transport on perfect rings.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open _root_.CategoryTheory AG Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {r : S.Rotor} {A B : R.Alg}

private lemma ratF_injective [PerfectRing A R.p] : Function.Injective (R.ratF A) := by
  have e : Gauge.wind R.σ Laurent.frob 1 = R.ratF A := by rw [Gauge.wind_one]; rfl
  rw [← e]
  exact Function.LeftInverse.injective (Gauge.wind_unwind _ _ _)

private lemma preimage_unique [PerfectRing A R.p]
    (m : r.Mild) {c : Badge r.dst A} {b b' : Badge S A}
    (hb : r.Halo c b) (hb' : r.Halo c b') : b = b' := by
  have e : b.data = b'.data := by
    rw [← r.matrix_left _ b.data, ← hb.matrix,hb'.matrix, r.matrix_left]
  refine Badge.ext e (funext fun i => ?_)
  rcases Nat.eq_zero_or_pos (S.profile i).word.length with zero|pos
  · rw [← hb.idle i zero,← hb'.idle i zero]
  let j : (S.profile i).Leg := ⟨0,pos⟩
  have h : b.posts i j = b'.posts i j := by
    rcases m ⟨i, .inl j⟩ with k | k
    · rw [← hb.steady i j k,← hb'.steady i j k]
    · apply ratF_injective
      rw [← hb.turn i j k,← hb'.turn i j k]
  rw [Badge.posts,Badge.posts,e] at h
  exact ratF_injective (mul_right_cancel h)

public noncomputable def Mild.badgeEquiv [PerfectRing A R.p] (m : r.Mild) :
    Badge S A ≃ Badge r.dst A where
  toFun b := (r.halo_exists b).choose
  invFun c := (r.halo_preimage c).choose
  left_inv b := preimage_unique m (r.halo_preimage _).choose_spec (r.halo_exists b).choose_spec
  right_inv c := m.halo_unique (r.halo_exists _).choose_spec (r.halo_preimage c).choose_spec

variable {c : Badge r.dst A} {b : Badge S A}

public theorem Mild.halo_iff [PerfectRing A R.p] (m : r.Mild) :
    r.Halo c b ↔ c = m.badgeEquiv b :=
  have h : r.Halo (m.badgeEquiv b) b := (r.halo_exists b).choose_spec
  ⟨fun e => m.halo_unique e h, fun e => e.symm ▸ h⟩

private lemma posts_map (b : Badge S A) (f : A ⟶ B) i j :
    (b.map f).posts i j = R.ratMap f (b.posts i j) := by
  rw [posts_score,posts_score,b.score_map]
  exact Tags.Framed.map_latFrame ..

public theorem Halo.push_map (h : r.Halo c b) (f : A ⟶ B) : r.Halo (c.map f) (b.map f) where
  matrix := by rw [Badge.map_data,h.matrix,Badge.map_data,(r.matrix ⊤).naturality]
  steady i j k := by rw [posts_map,posts_map,h.steady i j k]
  turn i j k := by rw [posts_map,posts_map,h.turn i j k,R.ratMap_F]
  idle i e := by rw [Badge.map_g,Badge.map_g,h.idle i e]

private lemma posts_smul (b : Badge S A) (v : R.JAll) i j :
    (v • b).posts i j = R.ratConst A (v i) * b.posts i j := by
  rw [Badge.posts, Badge.smul_g,Badge.smul_data,map_mul,R.ratConst_F,mul_assoc]; rfl

public theorem Halo.push_smul (h : r.Halo c b) (v : R.JAll) : r.Halo (v • c) (v • b) where
  matrix := h.matrix
  steady i j k := by rw [posts_smul,posts_smul,h.steady i j k]
  turn i j k := by rw [posts_smul,posts_smul,h.turn i j k,map_mul,R.ratConst_F]
  idle i e := by rw [Badge.smul_g,Badge.smul_g,h.idle i e]

private lemma posts_act (b : Badge S A) (a : S.Actor ⊤ A) (ha : a.Fits 0) i j :
    (b.act a ha).posts i j =
      b.posts i j * (Gauge.map (R.jetRat A) ((a i).1 (.inl j)).2)⁻¹ := by
  rw [posts_score,posts_score,b.score_act]
  apply eq_mul_inv_of_mul_eq
  exact Tags.Framed.post_act _ _ (.inl j)

private lemma actor_flank (r : S.Rotor) (x) (a : S.Actor ⊤ A) i j :
    ((r.actor x a i).1 (.inl ((r.wheel i).e j))).2 =
      Gauge.wind R.σ (R.psi ⊤ A) ((r.wheel i).k j) (((a i).1 (.inl j)).2) :=
  congrArg Prod.snd ((r.wheel i).flank_leg ..)

public theorem Halo.push_act (h : r.Halo c b) (a : S.Actor ⊤ A) (ha : a.Fits 0) :
    r.Halo (c.act _ (r.zero_fits ha b.data)) (b.act a ha) where
  matrix := by rw [Badge.act_data,Badge.act_data,h.matrix,r.matrix_zero ha]
  steady i j k := by
    rw [posts_act,posts_act,h.steady i j k,r.actor_flank,k,Gauge.wind_zero]
  turn i j k := by
    have e (g : Gauge R.n R.E (R.Jet ⊤ A)) :
        Gauge.map (R.jetRat A) (Gauge.wind R.σ (R.psi ⊤ A) 1 g) =
          R.ratF A (Gauge.map (R.jetRat A) g) := by
      rw [Gauge.wind_one]
      exact congrArg (fun z => Gauge.shiftMap R.σ z g) (R.jetRat_twist A)
    rw [posts_act,posts_act,h.turn i j k,r.actor_flank,k,e,map_mul,map_inv]
  idle i l := by
    have e : Actor.close i (r.actor b.data a) = Actor.close i a :=
      congrArg (Gauge.map (R.jetRat A)) ((r.wheel i).snd_arrow_empty _ l _ _)
    rw [Badge.act_g,Badge.act_g,h.idle i l,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
