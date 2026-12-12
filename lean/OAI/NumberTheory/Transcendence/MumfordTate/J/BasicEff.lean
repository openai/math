module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Basic
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import OAI.NumberTheory.Transcendence.Eff.Matrix

/-! # Basic effective rules for models and covers -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Effective Matrix

universe u v

@[effect] theorem can_glEntries :
    Can (ALL (n : Type u) [DecidableEq n] [Fintype n] [ERep n]
      (R : Type v) [CommRing R] [ERep R], getE (@glEntries n _ _ R _)) := by
  eff_intro' n R g p
  eff_via if p.1 then (g⁻¹).val p.2.1 p.2.2 else g.val p.2.1 p.2.2
  · eff
  · rcases p with ⟨_ | _, i, j⟩ <;> rfl

namespace Model

@[effect] theorem can_eqns :
    Can (ALL (n : Type) [ERep n], getE (@eqns n)) := by
  eff_intro' n (G, h)
  eff_apply h

@[effect] theorem can_mk :
    Can (ALL (n : Type) [ERep n], getE (@Model.mk n)) := by
  eff_intro' n (l, h)
  eff_apply h

@[effect] theorem can_enum :
    Can (ALL (n : Type) [ERep n], enumerate n ⟶ₑ enumerate (Model n)) := by
  eff_intro' n
  eff_enum @mk n
  · exact fun G => ⟨G.eqns, rfl⟩
  · eff
  · eff

end Model

namespace Cover

@[effect] theorem can_mk :
    Can (ALL (n : Type) [ERep n] (G : Model n), getE (@mk n G)) := by
  eff_intro' n G a b c
  eff_change getE a ∧ₑ getE b ∧ₑ getE c
  eff

@[effect] theorem can_m :
    Can (ALL (n : Type) [ERep n] (G : Model n), getE (@m n G)) := by
  eff_intro' n G (c, h)
  eff_rep at h
  eff

@[effect] theorem can_H :
    Can (ALL (n : Type) [ERep n] (G : Model n), getE (@H n G)) := by
  eff_intro' n G (c, h)
  eff_rep at h
  eff

@[effect] theorem can_loc :
    Can (ALL (n : Type) [ERep n] (G : Model n), getE (@loc n G)) := by
  eff_intro' n G (c, h)
  eff_rep at h
  eff

@[effect] theorem can_enum :
    Can (ALL (n : Type) [ERep n] (G : Model n), finData n ⟶ₑ enumerate (Cover G)) := by
  eff_intro' n G
  eff_enum fun c : Σ m, Model (Fin m) × (n → Fin m) => @mk n G c.1 c.2.1 c.2.2
  · exact fun c => ⟨⟨c.m, c.H, c.loc⟩, rfl⟩
  · eff
  · eff

end Cover

@[effect] theorem Model.can_mem_pts :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (R : Type) [CommRing R] [ERep R], ringOps R ⟶ₑ decEqE R ⟶ₑ
      INPUT (G : Model n) (x : GL n R), getE (x ∈ G.pts R)) := by
  eff_intro' n R G x
  rw [G.mem_pts]
  eff

namespace Cover

@[effect] theorem can_q :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (R : Type) [CommRing R] [ERep R] (G : Model n),
      finData n ⟶ₑ ringOps R ⟶ₑ decEqE R ⟶ₑ
      INPUT (c : Cover G) (y : GL (Fin c.m) R), getE (c.q y)) := by
  eff_intro' n R G c y
  let a := y.val.submatrix c.loc c.loc
  let b := (y⁻¹).val.submatrix c.loc c.loc
  eff_cases h : a * b = 1 ∧ b * a = 1
  · eff
  · have e : c.MapsTo y ⟨a, b, h.1, h.2⟩ := ⟨rfl, rfl⟩
    rw [e.q_eq]
    eff
  · eff_via (1 : GL n R)
    · eff
    unfold q
    split_ifs with hex
    · obtain ⟨x, hx⟩ := hex
      apply (h _).elim
      unfold a b
      rw [← hx.val, ← hx.inv]
      exact ⟨x.val_inv, x.inv_val⟩
    · rfl

@[effect] theorem can_mem_star :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (R : Type) [CommRing R] [ERep R] (G : Model n),
      finData n ⟶ₑ ringOps R ⟶ₑ finData R ⟶ₑ
      INPUT (c : Cover G) (x : GL n R), getE (x ∈ c.star R)) := by
  eff_intro' n R G c x
  eff_change getE (∃ y ∈ c.H.pts R, c.q y = x)
  eff

@[effect] theorem can_mem_Z :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (R : Type) [CommRing R] [ERep R] (G : Model n),
      finData n ⟶ₑ ringOps R ⟶ₑ decEqE R ⟶ₑ
      INPUT (c : Cover G) (y : GL (Fin c.m) R), getE (y ∈ c.Z R)) := by
  eff_intro' n R G c y
  eff_change getE (y ∈ c.H.pts R ∧ c.q y = 1)
  eff

end Cover

end OAI.NumberTheory.Transcendence.MumfordTate.J
