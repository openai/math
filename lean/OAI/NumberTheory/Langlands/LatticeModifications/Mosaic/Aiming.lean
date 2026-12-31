module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Dial

/-!
# Template frames

The frame in a factor at a vertex is the diagonal frame conjugated
by the chosen polygon basis. At a boundary vertex this diagonal
is scalar, so the conjugation drops out. This yields a simultaneous
formula for each edge by aiming at a permuted basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

variable {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)

abbrev Bases (A : Type) [CommRing A] := a.Block → Mat n A

variable {A B : Type} [CommRing A] [CommRing B]

def sendBases (f : A →+* B) : a.Bases A →* a.Bases B :=
  .pi fun b => (send f).comp (Pi.evalMonoidHom _ b)

variable (l : a.Levels) (g : a.Bases A) (z : Aˣ)

/-- Canonical choice of exponents. -/
def ruler (l : a.Levels) := (a.idxs l).exists_exponents.choose

lemma exponents_ruler : (a.idxs l).Exponents (a.ruler l) :=
  (a.idxs l).exists_exponents.choose_spec

variable {d : Fin (w.length+1) → E → Fin n → ℤ}

lemma ruler_eq (h : (a.idxs l).Exponents d) : a.ruler l = d := by
  funext v e j
  induction v using Fin.induction with
  | zero => rw [(a.exponents_ruler l).zero,h.zero]
  | succ i ih => rw [(a.exponents_ruler l).succ,h.succ,ih]

lemma exists_face :
    ∃ x : Fin (w.length+1) → Gauge n E A,
      (∀ v e, a.Boundary e v → x v e = dial z (fun _ => exponent w e v)) ∧
      ∀ b : a.Block, ∀ v, x (b.val.vertex v) b.val.factor =
        g b * dial z (a.ruler l (b.val.vertex v) b.val.factor) * (g b)⁻¹ := by
  have h (b : a.Block) (v : Fin (w.length+1)) (hv : a.Boundary b.val.factor v) :
      g b * dial z (a.ruler l v b.val.factor) * (g b)⁻¹ =
        dial z (fun _ => exponent w b.val.factor v) := by
    rw [funext (a.boundary_exp l (a.exponents_ruler l) _ _ hv),dial_comm,mul_inv_cancel_right]
  obtain ⟨p,h₁,h₂⟩ := a.exists_paste
    (fun e v => dial z (fun _ => exponent w e v))
    (fun b hb v => g ⟨b,hb⟩ * dial z (a.ruler l (b.vertex v) b.factor) * (g ⟨b,hb⟩)⁻¹)
    (fun b hb => h _ _ (a.boundary_start hb)) (fun b hb => h _ _ (a.boundary_end hb))
  exact ⟨fun v e => p e v,fun v e => h₁ e v,fun b => h₂ b.1 b.2⟩

def face : Fin (w.length+1) → Gauge n E A := (a.exists_face l g z).choose

lemma face_boundary (v) (e) (h : a.Boundary e v) :
    a.face l g z v e = dial z (fun _ => exponent w e v) :=
  (a.exists_face l g z).choose_spec.1 v e h

lemma face_vertex (b : a.Block) (v) (h : (a.idxs l).Exponents d) :
    a.face l g z (b.val.vertex v) b.val.factor =
      g b * dial z (d (b.val.vertex v) b.val.factor) * (g b)⁻¹ :=
  a.ruler_eq l h ▸ (a.exists_face l g z).choose_spec.2 b v

lemma face_zero : a.face l g z 0 = 1 := by
  funext e
  rw [face_boundary _ _ _ _ _ _ (a.boundary_zero e),exponent_zero,dial_zero]; rfl

lemma face_last : a.face l g z (Fin.last _) = 1 := by
  funext e
  rw [face_boundary _ _ _ _ _ _ (a.boundary_last e),a.exponent_last,dial_zero]; rfl

variable (i : Fin w.length)

open Classical in
def side : Gauge n E A := fun e =>
  if h : ∃ b : a.Block, b.val.factor = e ∧ b.val.Holds i then g h.choose else 1

lemma side_cases (e) : a.side g i e = 1 ∨ ∃ b, a.side g i e = g b := by
  unfold side; split
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inl rfl

private lemma wing {v} (hv : i.castSucc ≤ v) (hv' : v ≤ i.succ) (e) :
    a.face l g z v e * a.side g i e = a.side g i e * dial z (a.ruler l v e) := by
  unfold side; split
  · rename_i h
    generalize hb : h.choose = b
    have h₀ := hb ▸ h.choose_spec
    rcases h₀ with ⟨rfl,h₁,h₂⟩
    obtain ⟨u,rfl⟩ := b.val.exists_vertex (h₁.trans hv) (hv'.trans h₂)
    rw [face_vertex _ _ _ _ b _ (a.exponents_ruler l), inv_mul_cancel_right]
  · rename_i h
    have hv : a.Boundary e v := by
      intro b hb ee
      by_contra! hh
      exact h ⟨⟨b,hb⟩, ee, Nat.le_of_lt_succ (hh.1.trans_le hv'), hv.trans_lt hh.2⟩
    rw [mul_one,one_mul,face_boundary _ _ _ _ _ _ hv,
      funext (a.boundary_exp l (a.exponents_ruler l) _ _ hv)]

/-- Target basis at an edge. -/
def aim : Gauge n E A := fun e => a.side g i e * wall (perm a l i)

lemma aim_map (f : A →+* B) :
    Gauge.map f (a.aim l g i) = a.aim l (a.sendBases f g) i := by
  funext e
  change send f (a.side g i e * _) = _
  rw [map_mul,wall_map]
  refine congrArg (· * _) ?_
  simp only [side]
  split
  · rfl
  · rw [map_one]

lemma face_step :
    a.face l g z i.castSucc * a.aim l g i * (w.get i).diag z =
      a.face l g z i.succ * a.aim l g i := by
  funext e
  have le : i.castSucc ≤ i.succ := Fin.castSucc_lt_succ.le
  simp only [Pi.mul_apply,aim,← mul_assoc,
    a.wing l g z i le le_rfl, a.wing l g z i le_rfl le]
  simpa only [← mul_assoc] using congrArg (a.side g i e * ·)
    (a.wall_dial l i z (a.exponents_ruler l) e)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
