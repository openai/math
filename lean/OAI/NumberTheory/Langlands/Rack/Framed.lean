module

public import OAI.NumberTheory.Langlands.Preserves
public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Joint tests through framed extensions

An embedding of local metric systems can enlarge us to a system with
additional points. Joint tests transfer if each new point falls back
into the old system upon tensoring with a suitable spectator.
-/

namespace OAI.NumberTheory.Langlands.Rack

namespace Framed

variable {C : Ac} [Tensor C] [Rows C]
  {S T : LMS C} (e : S.Embedding T)
  {Ω : Type*} {J : JensenTest Ω} {g : Gens S Ω} {A B : Row C}

/-- Comes exactly from an old word. -/
def Old (J : JensenTest Ω) (g : Gens S Ω) (x : Ω → T A) : Prop :=
  ∃ z : Ω → S A, In J S g z ∧ ∀ s, e (z s) = x s

variable {e} {x : Ω → T A} {y : Ω → T B}

lemma Old.zero : Old e J g (fun _ ↦ (0 : T A)) :=
  ⟨_, .const 0, fun _ ↦ e.map_zero _⟩

lemma old_act (i : Row.Iso A B) :
    Old e J g (fun s ↦ T.act i (x s)) ↔ Old e J g x := by
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨_, .act i.symm hz, fun s ↦ by rw [e.map_act, h]; exact T.act_symm_act ..⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨_, .act i hz, fun s ↦ by rw [e.map_act, h]⟩

lemma Old.mul (hx : Old e J g x) (hy : Old e J g y) :
    Old e J g (fun s ↦ T.mul (x s) (y s)) := by
  obtain ⟨_,hx', a⟩ := hx
  obtain ⟨_,hy', b⟩ := hy
  exact ⟨_, .mul hx' hy', fun s ↦ by rw [e.map_mul, a, b]⟩

lemma Old.sum (hx : Old e J g x) (hy : Old e J g y) (h : A.Same B) :
    Old e J g (fun s ↦ T.sum h (x s) (y s)) := by
  obtain ⟨_,hx', a⟩ := hx
  obtain ⟨_,hy', b⟩ := hy
  exact ⟨_, .sum h hx' hy', fun s ↦ by rw [e.map_sum, a, b]⟩

/-- Old after padding. -/
def Sat (e : S.Embedding T) (J : JensenTest Ω) (g : Gens S Ω) (x : Ω → T A) : Prop :=
  ∃ p, Old e J g (fun s ↦ T.mul (x s) (0 : T p))

lemma Old.sat (hx : Old e J g x) : Sat e J g x :=
  ⟨1, hx.mul .zero⟩

lemma Sat.act (hx : Sat e J g x) (i : Row.Iso A B) :
    Sat e J g (fun s ↦ T.act i (x s)) := by
  obtain ⟨p, hp⟩ := hx
  use p
  simpa only [T.act_mul, T.act_zero] using (old_act (i.mul (.refl p))).mpr hp

lemma Sat.strip (hx : Sat e J g (fun s ↦ T.mul (x s) (0 : T B))) : Sat e J g x := by
  obtain ⟨p, hp⟩ := hx
  use B * p
  simpa only [T.act_mulAssoc, T.mul_zero_zero] using
    (old_act (.mulAssoc A B p)).mpr hp

lemma Sat.mul_old (hx : Sat e J g x) (hy : Old e J g y) :
    Sat e J g (fun s ↦ T.mul (x s) (y s)) := by
  obtain ⟨p, hp⟩ := hx
  have z : Sat e J g (fun s ↦ T.mul (y s) (x s)) := by
    use p
    rw [← old_act (.mulAssoc B A p)]
    simpa only [T.act_mulAssoc] using hy.mul hp
  simpa only [T.act_mulComm] using z.act (.mulComm B A)

lemma Sat.mul (hx : Sat e J g x) (hy : Sat e J g y) :
    Sat e J g (fun s ↦ T.mul (x s) (y s)) := by
  obtain ⟨p, hp⟩ := hy
  apply Sat.strip (B := p)
  have h : Sat e J g
      (fun s ↦ T.act (.mulAssoc A B p) (T.mul (T.mul (x s) (y s)) 0)) := by
    simpa only [T.act_mulAssoc] using hx.mul_old hp
  simpa only [T.act_symm_act] using h.act (.symm (.mulAssoc A B p))

lemma Sat.shift (hx : Sat e J g x) {h} (hh : h ∈ J.h) :
    Sat e J g (fun s ↦ shift (x s) (h s)) := by
  obtain ⟨p, _, hp, a⟩ := hx
  exact ⟨p, _, .shift hh hp, fun s ↦ by rw [e.map_shift, a]; exact (T.shift_mul ..).symm⟩

lemma Old.pad (p q : Row C) (hx : Old e J g (fun s ↦ T.mul (x s) (0 : T p))) :
    Old e J g (fun s ↦ T.mul (x s) (0 : T (p * q))) := by
  simpa only [T.act_mulAssoc, T.mul_zero_zero] using
    (old_act (.mulAssoc A p q)).mpr (hx.mul .zero)

lemma Sat.sum (hx : Sat e J g x) (hy : Sat e J g y) (h : A.Same B) :
    Sat e J g (fun s ↦ T.sum h (x s) (y s)) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  have hq' : Old e J g (fun s ↦ T.mul (y s) (0 : T (p * q))) := by
    simpa only [T.act_mul, T.act_refl, T.act_zero] using
      (old_act (.mul (.refl B) (.mulComm q p))).mpr (hq.pad q p)
  use p * q
  rw [← old_act (.sumMul h (p * q))]
  simpa only [T.act_sumMul] using (hp.pad p q).sum hq' (h.mul .rfl)

variable (fr : ∀ ⦃A⦄ (x : T A), ∃ p, ∃ (y : S (A * p)), e y = T.mul x 0)

include fr

lemma sat_const (z : T A) : Sat e J g (fun _ ↦ z) := by
  obtain ⟨p,z', h⟩ := fr z
  exact ⟨p, _, .const z', fun _ ↦ h⟩

lemma sat (hx : In J T (fun B ↦ (fun z s ↦ e (z s)) '' g B) x) :
    Sat e J g x := by
  induction hx with
  | var h =>
    obtain ⟨z, hz, rfl⟩ := h
    exact Old.sat ⟨z, .var hz, fun _ ↦ rfl⟩
  | const z => exact sat_const fr z
  | act i _ ih => exact ih.act i
  | sum h _ _ ix iy => exact ix.sum iy h
  | mul _ _ ix iy => exact ix.mul iy
  | shift h _ ix => exact ix.shift h

lemma test (j : Joint J S g) (hx : Sat e J g x) (z : T A) :
    gap (x J.center) z ≤ J.source (fun s ↦ gap (x s) z) := by
  obtain ⟨p, h⟩ := hx
  obtain ⟨q,z', b⟩ := fr (T.mul z (0 : T p))
  obtain ⟨x',hx', a⟩ := h.mul (Old.zero (A := q))
  have eq (s) : gap (x' s) z' = gap (x s) z := by
    rw [← e.gap_map, a, b]
    simp only [T.gap_mul_left]
  simpa only [eq] using j.test hx' z'

end Framed

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C} (e : S.Embedding T)
  (fr : ∀ ⦃A⦄ (x : T A), ∃ p, ∃ (y : S (A * p)), e y = T.mul x 0)

include fr

/-- Joint tests pass through a framed embedding. -/
public lemma Joint.framed {Ω : Type*} {J : JensenTest Ω} {g : Gens S Ω}
    (j : Joint J S g) :
    Joint J T (fun A ↦ (fun z s ↦ e (z s)) '' g A) where
  bounded := by
    rintro _ _ ⟨x, hx, rfl⟩
    obtain ⟨_, h⟩ := (j.bounded hx).dist_le 0
    exact HasBound.of_dist_le fun s ↦ (e.dist_zero _).trans_le (h s)
  rank := by
    rintro _ _ ⟨x, hx, rfl⟩
    simpa only [e.rk_map] using j.rank hx
  test hx := Framed.test fr j (Framed.sat fr hx)

/-- Sound tests pass through a framed embedding. -/
public lemma preserves_framed : Preserves S T (fun A ↦ A) (fun x ↦ e x) := by
  intro _ _ _ _ _ h
  refine ⟨_, ⟨h.toJoint.framed e fr, ?_, ?_⟩, fun _ _ hx ↦ ⟨_, hx, rfl⟩⟩
  · rintro A _ ⟨_, hx, rfl⟩
    exact (e.continuous A).comp (h.continuous hx)
  · rintro A _ ⟨_, hx, rfl⟩ s
    simpa only [LMS.Centered, ← e.map_mul, e.dist_zero] using h.centered hx s

end OAI.NumberTheory.Langlands.Rack
