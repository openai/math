module

public import OAI.NumberTheory.ShaFiniteness.Jets.Taylor

/-! # Moving Taylor expansion

We need the coefficients as rational functions of the base point,
including regularity and specialization at *every* point where
the function is regular.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Filter

variable {E : Geo} {P Q : Pt} {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

namespace Read

def Matches (A : Read E P R) (X : Jet n (FF E)) (x : Jet n R) : Prop :=
  ∀ i, (cf i X).Reg P ∧ A.get (cf i X) = cf i x

variable {A : Read E P R} {X Y : Jet n (FF E)} {x y : Jet n R}

lemma Matches.unique (h : A.Matches X x) (k : A.Matches X y) : x = y :=
  Jet.ext fun i => (h i).2.symm.trans (k i).2

lemma matches_iff :
    A.Matches X x ↔ ∃ p : Jet n (localRing E P),
      extend (localRing E P).val.toRingHom p = X ∧ extend A.hom.toRingHom p = x := by
  constructor
  · intro h
    refine ⟨pack (fun i => ⟨_,(h i).1⟩), ?_, ?_⟩
    · ext; rw [cf_extend, cf_pack]; rfl
    · ext i; rw [cf_extend, cf_pack]; exact (h i).2
  rintro ⟨p, rfl, rfl⟩ i
  rw [cf_extend, cf_extend]
  exact ⟨(cf i p).property, rfl⟩

lemma Matches.add (hx : A.Matches X x) (hy : A.Matches Y y) :
    A.Matches (X + Y) (x + y) := by
  obtain ⟨p,rfl,rfl⟩ := matches_iff.mp hx
  obtain ⟨q,rfl,rfl⟩ := matches_iff.mp hy
  exact matches_iff.mpr ⟨p + q, map_add .., map_add ..⟩

lemma Matches.mul (hx : A.Matches X x) (hy : A.Matches Y y) :
    A.Matches (X * Y) (x * y) := by
  obtain ⟨p,rfl,rfl⟩ := matches_iff.mp hx
  obtain ⟨q,rfl,rfl⟩ := matches_iff.mp hy
  exact matches_iff.mpr ⟨p * q, map_mul .., map_mul ..⟩

lemma Matches.sub (hx : A.Matches X x) (hy : A.Matches Y y) :
    A.Matches (X - Y) (x - y) := by
  obtain ⟨p,rfl,rfl⟩ := matches_iff.mp hx
  obtain ⟨q,rfl,rfl⟩ := matches_iff.mp hy
  exact matches_iff.mpr ⟨p - q, map_sub .., map_sub ..⟩

lemma matches_con (A : Read E P R) {f} (hf : Reg (E := E) f P) (n) :
    A.Matches (con n f) (con n (A.get f)) := by
  intro i
  rw [cf_con, cf_con]; split
  · exact ⟨hf,rfl⟩
  · exact ⟨reg_zero .., A.zero⟩

lemma Matches.inverse {x y : Jet n ℂ} (hx : (here E P).Matches X x) (hy : x*y = 1) :
    (here E P).Matches (Ring.inverse X) y := by
  rcases eq_zero_or_neZero n with rfl | hn
  · exact fun i => Fin.elim0 i
  obtain ⟨p,rfl,rfl⟩ := matches_iff.mp hx
  have hu := Jet.unit.mp (IsUnit.of_mul_eq_one _ hy)
  rw [cf_extend] at hu
  have hj : (cf 0 p).val.Jump P 0 := jump_zero_iff.mpr hu.ne_zero
  have hp : IsUnit p := Jet.unit.mpr
    (IsUnit.of_mul_eq_one ⟨_, (hj.inv.congr (by decide)).reg⟩
      (Subtype.ext (mul_inv_cancel₀ hj.ne)))
  rw [matches_iff]
  refine ⟨Ring.inverse p, ?_, ?_⟩
  · apply (hp.map (extend (localRing E P).val.toRingHom)).mul_right_inj.mp
    rw [← map_mul, Ring.mul_inverse_cancel _ hp, map_one, Ring.mul_inverse_cancel _ (hp.map _)]
  · apply (hp.map (extend (here E P).hom.toRingHom)).mul_right_inj.mp
    rw [hy, ← map_mul, Ring.mul_inverse_cancel _ hp, map_one]

end Read

namespace Moving

variable {l : Filter Pt} {f g : Pt → FF E}

/-- Families of functions whose jets at zero are rational in the parameter. -/
def Visible (n : ℕ) (l : Filter Pt) (f : Pt → FF E) : Prop :=
  ∃ X : Jet n (FF E), ∀ᶠ Q in l, (f Q).Reg 0 ∧
    (Read.here E Q).Matches X ((taylorAt E n 0).get (f Q))

lemma Visible.congr (hf : Visible n l f) (e : f =ᶠ[l] g) : Visible n l g := by
  obtain ⟨X,hX⟩ := hf
  refine ⟨X, ?_⟩
  filter_upwards [hX,e] with Q h k
  rwa [← k]

lemma fixed {u : FF E} (hu : u.Reg 0) : Visible n l (fun _ => u) := by
  refine ⟨extend constant ((taylorAt E n 0).get u), .of_forall fun _ => ⟨hu,fun i => ?_⟩⟩
  rw [cf_extend]
  exact ⟨reg_constant .., eval_constant ..⟩

lemma scalar {u : FF E} {c : Pt → ℂ} (hu : ∀ᶠ Q in l, u.Reg Q ∧ u.eval Q = c Q) :
    Visible n l (fun Q => constant (E := E) (c Q)) := by
  refine ⟨con n u, ?_⟩
  filter_upwards [hu] with Q h
  refine ⟨reg_constant .., ?_⟩
  rw [Read.const, ← h.2]
  exact (Read.here E Q).matches_con h.1 n

lemma Visible.add (hf : Visible n l f) (hg : Visible n l g) :
    Visible n l (fun Q => f Q + g Q) := by
  obtain ⟨X,hX⟩ := hf
  obtain ⟨Y,hY⟩ := hg
  refine ⟨X + Y, ?_⟩
  filter_upwards [hX,hY] with Q h k
  rw [Read.add _ h.1 k.1]
  exact ⟨h.1.add k.1, h.2.add k.2⟩

lemma Visible.mul (hf : Visible n l f) (hg : Visible n l g) :
    Visible n l (fun Q => f Q * g Q) := by
  obtain ⟨X,hX⟩ := hf
  obtain ⟨Y,hY⟩ := hg
  refine ⟨X * Y, ?_⟩
  filter_upwards [hX,hY] with Q h k
  rw [Read.mul _ h.1 k.1]
  exact ⟨h.1.times k.1, h.2.mul k.2⟩

lemma Visible.sub (hf : Visible n l f) (hg : Visible n l g) :
    Visible n l (fun Q => f Q - g Q) := by
  obtain ⟨X,hX⟩ := hf
  obtain ⟨Y,hY⟩ := hg
  refine ⟨X - Y, ?_⟩
  filter_upwards [hX,hY] with Q h k
  rw [Read.sub _ h.1 k.1]
  exact ⟨h.1.sub k.1, h.2.sub k.2⟩

lemma Visible.inv (hf : Visible n l f) (hj : ∀ᶠ Q in l, (f Q).Jump 0 0) :
    Visible n l (fun Q => (f Q)⁻¹) := by
  obtain ⟨X,hX⟩ := hf
  refine ⟨Ring.inverse X, ?_⟩
  filter_upwards [hX,hj] with Q h j
  have hr := (j.inv.congr (by decide)).reg
  exact ⟨hr, h.2.inverse (by rw [← Read.mul _ h.1 hr, mul_inv_cancel₀ j.ne, Read.one])⟩

lemma Visible.div (hf : Visible n l f) (hg : Visible n l g)
    (hj : ∀ᶠ Q in l, (g Q).Jump 0 0) : Visible n l (fun Q => f Q / g Q) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hj)

lemma addition (B : Pt) {A : Pt} (hA : A ≠ 0) :
    let X := constant (E := E) (E.T.x A)
    let Y := constant (E := E) (E.T.y A)
    let S := (Y - shift B (y E)) / (X - shift B (x E))
    shift (A+B) (x E) = S*S - X - shift B (x E) ∧
      shift (A+B) (y E) = S * (X - shift (A+B) (x E)) - Y := by
  intro X Y S
  suffices h : ∀ᶠ Q in cofinite,
      (shift (A+B) (x E)).eval Q = (S*S - X - shift B (x E)).eval Q ∧
      (shift (A+B) (y E)).eval Q = (S * (X - shift (A+B) (x E)) - Y).eval Q by
    exact ⟨FF.ext (h.mono fun _ => And.left), FF.ext (h.mono fun _ => And.right)⟩
  have ht (C) : ∀ᶠ Q in cofinite, Q + B ≠ C := by simp [← eq_sub_iff_add_eq]
  filter_upwards [ht 0, ht A, ht (-A)] with Q h0 h₁ h₂
  have ne : E.T.x A ≠ E.T.x (Q+B) := Ne.symm
    ((E.T.x_eq_iff h0 hA).not.mpr (not_or.mpr ⟨h₁,h₂⟩))
  have nv : A + (Q+B) ≠ 0 := by rwa [add_comm, Ne, ← eq_neg_iff_add_eq_zero]
  have hx : (shift B (x E)).Reg Q := (reg_shift ..).mpr (reg_x h0)
  have hy : (shift B (y E)).Reg Q := (reg_shift ..).mpr (reg_y h0)
  have hX : X.Reg Q := reg_constant ..
  have hY : Y.Reg Q := reg_constant ..
  have hj : (X - shift B (x E)).Jump Q 0 := by
    rw [jump_zero_iff, eval_sub hX hx, sub_ne_zero]
    simpa [X]
  have hS : S.Reg Q := (hY.sub hy).over hj
  have slope : S.eval Q = E.T.slope A (Q+B) := by
    rw [show S = _ / _ from rfl, eval_div (hY.sub hy) hj, eval_sub hY hy,
      eval_sub hX hx, E.T.slope_formula hA h0 nv, ite_eq_right ne]
    simp [X,Y]
  have hs : (shift (A+B) (x E)).Reg Q := (reg_shift ..).mpr
    (reg_x (by rwa [add_left_comm]))
  rw [eval_sub ((hS.times hS).sub hX) hx, eval_sub (hS.times hS) hX, eval_mul hS hS,
      eval_sub (hS.times (hX.sub hs)) hY, eval_mul hS (hX.sub hs), eval_sub hX hs, slope]
  simp only [eval_shift, eval_x, eval_y, X,Y,eval_constant]
  rw [add_left_comm Q, ← sq]
  have ch := E.T.chord hA h0 nv
  exact ⟨ch.x_add,ch.y_add⟩

lemma visible_shift {f : FF E} (hf : f.Reg P) (n) :
    Visible n (cofinite ⊔ pure P) (fun Q => shift Q f) := by
  let l := cofinite ⊔ pure P
  -- Choose a decomposition for the addition formula.
  obtain ⟨B,hB⟩ := exists_ne (0 : Pt)
  have h (T) : ∀ᶠ D in cofinite, P + D ≠ T := by simp [add_comm P, ← eq_sub_iff_add_eq]
  obtain ⟨D,h₀,h₁,h₂⟩ := ((h 0).and ((h B).and (h (-B)))).exists
  have ht (T) (ht : P+D ≠ T) : ∀ᶠ Q in l, Q + D ≠ T :=
    eventually_sup.mpr ⟨by simp [← eq_sub_iff_add_eq], eventually_pure.mpr ht⟩
  have hsum : P + (D+B) ≠ 0 := by rwa [← add_assoc, Ne, ← eq_neg_iff_add_eq_zero]
  -- Chord through Q+D and B+variable.
  have hx : (shift B (x E)).Reg 0 := by simpa using reg_x (E := E) hB
  have hy : (shift B (y E)).Reg 0 := by simpa using reg_y (E := E) hB
  let X := fun Q => constant (E := E) (E.T.x (Q+D))
  let Y := fun Q => constant (E := E) (E.T.y (Q+D))
  let S := fun Q => (Y Q - shift B (y E)) / (X Q - shift B (x E))
  have hX : Visible n l X := by
    apply scalar (u := shift D (x E))
    filter_upwards [ht _ h₀] with Q hQ
    exact ⟨(reg_shift ..).mpr (reg_x hQ), by simp⟩
  have hY : Visible n l Y := by
    apply scalar (u := shift D (y E))
    filter_upwards [ht _ h₀] with Q hQ
    exact ⟨(reg_shift ..).mpr (reg_y hQ), by simp⟩
  have hS : Visible n l S := by
    refine (hY.sub (fixed hy)).div (hX.sub (fixed hx)) ?_
    filter_upwards [ht _ h₀, ht _ h₁, ht _ h₂] with Q hQ hQ₁ hQ₂
    rw [jump_zero_iff, eval_sub (reg_constant ..) hx, sub_ne_zero,
      eval_constant, eval_shift, zero_add, eval_x]
    exact (E.T.x_eq_iff hQ hB).not.mpr (not_or.mpr ⟨hQ₁,hQ₂⟩)
  have hX' : Visible n l (fun Q => shift Q (shift (D+B) (x E))) := by
    apply (((hS.mul hS).sub hX).sub (fixed hx)).congr
    filter_upwards [ht _ h₀] with Q hQ
    rw [shift_shift, ← add_assoc]
    exact (addition B hQ).1.symm
  -- Generate the local ring.
  refine gen_regular (S := fun g => Visible n l (fun Q => shift Q g))
    ?_ hX' ?_ ?_ ?_ hsum ?_ hf
  · intro c; simp only [map_constant]; exact fixed (reg_constant ..)
  · apply ((hS.mul (hX.sub hX')).sub hY).congr
    filter_upwards [ht _ h₀] with Q hQ
    simp only [shift_shift, ← add_assoc]
    exact (addition B hQ).2.symm
  · intro a b ha hb; simp only [map_add]; exact ha.add hb
  · intro a b ha hb; simp only [map_mul]; exact ha.mul hb
  · intro a b ha hb hj
    simp only [map_div₀]
    apply ha.div hb
    simp only [eval_shift, zero_add, jump_zero_iff]
    exact eventually_sup.mpr ⟨generic_ne hj.ne, eventually_pure.mpr hj.eval_ne⟩

end Moving

namespace Moving

def Lift (f : FF E) (X : Jet n (FF E)) (Q : Pt) : Prop :=
  (Read.here E Q).Matches X ((taylorAt E n Q).get f)

variable {f : FF E} {X Y : Jet n (FF E)}

lemma exists_at (hf : f.Reg P) (n) :
    ∃ X : Jet n (FF E), (∀ᶠ Q in cofinite, Lift f X Q) ∧ Lift f X P := by
  obtain ⟨X,h⟩ := visible_shift hf n
  refine ⟨X, ?_⟩
  suffices h : ∀ᶠ Q in cofinite ⊔ pure P, Lift f X Q by rwa [eventually_sup, eventually_pure] at h
  filter_upwards [h] with Q hQ
  have := hQ.2
  rw [taylor_shift, zero_add] at this
  exact this

lemma exists_generic (f : FF E) (n) :
    ∃ X : Jet n (FF E), ∀ᶠ Q in cofinite, Lift f X Q := by
  obtain ⟨P,hP⟩ := f.generic_reg.exists
  obtain ⟨X,h,_⟩ := exists_at hP n
  exact ⟨X,h⟩

lemma unique (hx : ∀ᶠ Q in cofinite, Lift f X Q) (hy : ∀ᶠ Q in cofinite, Lift f Y Q) :
    X = Y := by
  ext i
  apply FF.ext
  filter_upwards [hx,hy] with Q h k
  exact (h i).2.trans (k i).2.symm

def raw (n) (f : FF E) := (exists_generic f n).choose

lemma eq (h : ∀ᶠ Q in cofinite, Lift f X Q) : raw n f = X :=
  unique (exists_generic f n).choose_spec h

lemma spec (n) (hf : f.Reg P) : Lift f (raw n f) P := by
  obtain ⟨X,h,k⟩ := exists_at hf n
  rwa [eq h]

lemma constants (c) : raw n (constant (E := E) c) = algebraMap ℂ _ c := by
  apply eq
  refine .of_forall fun Q => ?_
  rw [Lift, Read.const]
  simpa [Jet.algebraMap_apply, FF.algebraMap_eq] using
    (Read.here E Q).matches_con (reg_constant _ c) n

end Moving

/-- Taylor in the generic point. -/
@[no_expose] def moving (n : ℕ) : FF E →ₐ[ℂ] Jet n (FF E) where
  toFun := Moving.raw n
  commutes' := Moving.constants
  map_one' := by simpa using Moving.constants (E := E) (n := n) 1
  map_zero' := by simpa using Moving.constants (E := E) (n := n) 0
  map_add' f g := by
    apply Moving.eq
    filter_upwards [f.generic_reg,g.generic_reg] with Q h k
    rw [Moving.Lift, Read.add _ h k]
    exact Read.Matches.add (Moving.spec n h) (Moving.spec n k)
  map_mul' f g := by
    apply Moving.eq
    filter_upwards [f.generic_reg,g.generic_reg] with Q h k
    rw [Moving.Lift, Read.mul _ h k]
    exact Read.Matches.mul (Moving.spec n h) (Moving.spec n k)

variable {f : FF E}

lemma moving_reg (i : Fin n) (hf : f.Reg P) : (cf i (moving n f)).Reg P :=
  (Moving.spec n hf i).1

lemma moving_eval (i : Fin n) (hf : f.Reg P) :
    (cf i (moving n f)).eval P = cf i ((taylorAt E n P).get f) :=
  (Moving.spec n hf i).2

@[simp] lemma moving_cf_zero [NeZero n] (f : FF E) : cf 0 (moving n f) = f := by
  apply FF.ext
  filter_upwards [f.generic_reg] with Q h
  rw [moving_eval _ h, Read.cf_zero]

lemma moving_shift (i : Fin n) (A) (f : FF E) :
    cf i (moving n (shift A f)) = shift A (cf i (moving n f)) := by
  apply FF.ext
  filter_upwards [(shift A f).generic_reg] with Q h
  rw [moving_eval _ h, eval_shift, moving_eval _ ((reg_shift ..).mp h), taylor_shift]

namespace Read

open Classical in
private def movingRaw (A : Read E P R) (n) (f : FF E) : Jet n R :=
  if f.Reg P then pack (fun i => A.get (cf i (moving n f))) else 0

private lemma matchesRaw (A : Read E P R) (n) (hf : f.Reg P) :
    A.Matches (moving n f) (A.movingRaw n f) := by
  rw [movingRaw, ite_eq_left hf]
  exact fun i => ⟨moving_reg i hf, by rw [cf_pack]⟩

/-- Taylor to order n with the center read according to A. -/
@[no_expose] def move (A : Read E P R) (n) : Read E P (Jet n R) where
  get := A.movingRaw n
  pole hf := by rw [movingRaw, ite_eq_right hf]
  const c := by
    apply (A.matchesRaw n (reg_constant _ c)).unique
    rw [← FF.algebraMap_eq, AlgHom.commutes, Jet.algebraMap_apply,
      Jet.algebraMap_apply (R := R), FF.algebraMap_eq, ← A.const]
    exact A.matches_con (reg_constant ..) n
  add hf hg := by
    apply (A.matchesRaw n (hf.add hg)).unique
    rw [map_add]
    exact (A.matchesRaw n hf).add (A.matchesRaw n hg)
  mul hf hg := by
    apply (A.matchesRaw n (hf.times hg)).unique
    rw [map_mul]
    exact (A.matchesRaw n hf).mul (A.matchesRaw n hg)

lemma cf_move (A : Read E P R) (hf : f.Reg P) (i : Fin n) :
    cf i ((A.move n).get f) = A.get (cf i (moving n f)) :=
  (A.matchesRaw n hf i).2.symm

@[simp] lemma cf_zero_move [NeZero n] (A : Read E P R) (f) :
    cf 0 ((A.move n).get f) = A.get f := by
  by_cases hf : f.Reg P
  · rw [cf_move _ hf, moving_cf_zero]
  rw [pole _ hf, A.pole hf, map_zero]

lemma cf_eval_move {k} [NeZero k] (A : Read E P (Jet k ℂ)) (f) (i : Fin n) :
    cf 0 (cf i ((A.move n).get f)) = cf i ((taylorAt E n P).get f) := by
  by_cases hf : f.Reg P
  · rw [cf_move _ hf, cf_zero, moving_eval _ hf]
  rw [pole _ hf, pole _ hf]
  simp

lemma move_constantAt (f : FF E) :
    ((constantAt E P R).move n).get f = extend (algebraMap ℂ R) ((taylorAt E n P).get f) := by
  by_cases hf : f.Reg P
  · ext; rw [cf_move _ hf, cf_extend, constantAt_get, moving_eval _ hf]
  rw [pole _ hf, pole _ hf, map_zero]

lemma move_atPoint (A : Read E P R) (Q) (n) :
    (A.atPoint Q).move n = (A.move n).atPoint Q := by
  apply Read.ext
  intro f hf
  ext i
  rw [cf_move _ hf, atPoint_get, atPoint_get, cf_move _ (by simpa), moving_shift]

end Read
end OAI.NumberTheory.ShaFiniteness.Jets
