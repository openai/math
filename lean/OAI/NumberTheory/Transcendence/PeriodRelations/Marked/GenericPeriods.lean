module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.PeriodColumns
import OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange

/-!
# Generic period seeds

Betti marking plus a tuple of relative de Rham classes giving a frame
on the generic fiber (in cohomology computed by ordinary de Rham).
Any other tuple is, after shrinking, given by regular functions in
the seed tuple, also upon specialization. Specialization can be
read off as a relation of period columns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Cell Geo Matrix Tame
open Filter

variable {k : Type} [Field k] [CharZero k]
variable {M P N : ModelQ k}
open ModelQ

variable {X Y : Cell (SchFT M)}
variable {i : ℤ} {m n : Type}

lemma Fiber.gen_evalN {e : M ≤ N} (x' : Fiber X (into e)) (x : Fiber X M.inc)
    (u : X.HN i) :
    (x'.gen x).evalN i (x'.π.pullN i u) = x.evalN i u :=
  congrArg _ (x'.gen_pullN x u)

structure Seed (X : Cell (SchFT M)) (i : ℤ) (m : Type) where
  r : BFrame X i m
  w : m → X.HN i
  good : ∃ x : Fiber X M.inc, Function.Bijective (x.cell.fromN i) ∧
    FormsBasis k (fun a => x.evalN i (w a))

namespace Seed

variable (u : Seed X i m)

def restrict {e : M ≤ N} (x' : Fiber X (into e)) : Seed x'.cell i m where
  r := u.r.restrict x'.cart
  w j := x'.π.pullN i (u.w j)
  good := by
    obtain ⟨x,h,b⟩ := u.good
    exact ⟨x'.gen x,h,b.congr fun _ => (x'.gen_evalN x _).symm⟩

end Seed

lemma ModelQ.eventually_mem (x : k) :
    ∀ᶠ M : ModelQ k in atTop, x ∈ M.A := by
  cases isEmpty_or_nonempty (ModelQ k) with
  | inl => exact Eventually.of_forall (fun M => isEmptyElim M)
  | inr h =>
    obtain ⟨N, _, hn⟩ := (Classical.choice h).exists_rep x
    filter_upwards [eventually_ge_atTop N] with M e
    exact (show N.A ≤ M.A from e) hn

lemma ModelQ.eventually_matrix [Finite m] [Finite n] (D : Matrix m n k) :
    ∀ᶠ M : ModelQ k in atTop, ∃ d : Matrix m n M, d.map M.inc = D := by
  filter_upwards [eventually_all.mpr fun a =>
    eventually_all.mpr fun b => eventually_mem (D a b)] with M h
  exact ⟨Matrix.of fun a b => ⟨_, h a b⟩, rfl⟩

variable [SpreadKit]

lemma Fiber.spread_relation [Fintype m] [Finite n]
    (x : Fiber X M.inc) (w : m → X.HN i) (z : n → X.HN i) (d : Matrix m n M)
    (h : Expresses (d.map M.inc) (fun j => x.π.pullN i (z j)) (fun j => x.π.pullN i (w j))) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x' : Fiber X (into e)),
      Expresses (d.map (into e))
        (fun j => x'.π.pullN i (z j)) (fun j => x'.π.pullN i (w j)) := by
  have p (j) : x.π.pullN i (z j) = x.π.pullN i (∑ a, d a j • w a) := by
    simpa only [map_sum, map_smulₛₗ, Matrix.map_apply] using h.eq j
  filter_upwards [eventually_all.mpr (fun j => x.spread_HN_eq (p j))] with _ h' e x'
  exact ⟨fun j => by simpa only [map_sum, map_smulₛₗ, Matrix.map_apply] using h' j e x'⟩

namespace Seed

variable (u : Seed X i m)

def Q (t : M →+* ℂ) : Matrix m m ℂ := u.r.cols u.w t

variable [Fintype m]

lemma restrict_Q {e : M ≤ N} (x' : Fiber X (into e)) (c : N →+* ℂ) :
    (u.restrict x').Q c = u.Q (c.comp (into e)) :=
  u.r.cols_restrict ..

lemma unit_Q [DecidableEq m] (s : k →+* ℂ) :
    IsUnit (u.Q (s.comp M.inc)) := by
  obtain ⟨x,_,h⟩ := u.good
  exact (u.r.unit_cols_iff s x _).mpr h

/-- Any tuple of columns can be expressed via a seed, uniformly. -/
lemma express [Finite n] (z : n → X.HN i) :
    ∃ (N : ModelQ k) (e : M ≤ N) (D : Matrix m n N),
    ∀ t : N →+* ℂ,
      u.r.cols z (t.comp (into e)) =
        u.Q (t.comp (into e)) * D.map t := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨x,hx,hb⟩ := u.good
  let D := hb.basis.toMatrix (fun j => x.evalN i (z j))
  have hD : Expresses D (fun j => x.π.pullN i (z j)) (fun j => x.π.pullN i (u.w j)) := by
    apply Expresses.of_mapₛₗ (f := x.cell.fromN i) hx.1
    exact (Expresses.basis ..).congr_right (congrFun hb.coe_basis)
  obtain ⟨N,e,d,hd⟩ := ((eventually_ge_atTop M).and (eventually_matrix D)).exists
  let y := Fiber.std X (into e)
  let w' := fun j => y.π.pullN i (u.w j)
  let z' := fun j => y.π.pullN i (z j)
  have h := (y.gen x).spread_relation w' z' d
    (by
      rw [hd]
      exact hD.congr (fun _ => (y.gen_pullN x _).symm) (fun _ => (y.gen_pullN x _).symm))
  obtain ⟨P,p,hP⟩ := ((eventually_ge_atTop N).and h).exists
  refine ⟨P,e.trans p,d.map (into p), fun t => ?_⟩
  let y' := Fiber.std y.cell (into p)
  let r' := u.r.restrict y.cart
  have eq := (r'.restrict y'.cart).cols_linear _ _ _ (hP p y') t
  unfold w' z' r' at eq
  rwa [BFrame.cols_restrict, BFrame.cols_restrict,
    BFrame.cols_restrict, BFrame.cols_restrict] at eq

end Seed

def Seedable (X : Cell (SchFT M)) (i : ℤ) : Prop :=
  ∃ n : ℕ, Nonempty (Seed X i (Fin n))

omit [SpreadKit] in
lemma Seedable.restrict (h : Seedable X i)
    {e : M ≤ N} (x : Fiber X (into e)) :
    Seedable x.cell i := by
  obtain ⟨n,⟨u⟩⟩ := h
  exact ⟨n, ⟨u.restrict x⟩⟩

lemma Soft.eventually_seed (h : Soft X) (i : ℤ) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (y : Fiber X (into e)), Seedable y.cell i := by
  let x := Fiber.std X M.inc
  obtain ⟨s⟩ := M.complex
  obtain ⟨n,⟨v⟩⟩ := x.cell.exists_frames s i
  have hb : finrank k (x.cell.HD i) = Nat.card (Fin n) := by
    rw [finrank_eq_card_basis v.d, Nat.card_eq_fintype_card]
  have iso := h.fromN s x i
  choose w hw using fun j => iso.2 (v.d j)
  filter_upwards [eventually_all.mpr (fun j => x.spread_HN (w j)),
      eventually_BFrame x i hb] with N hl hr e y
  obtain ⟨r⟩ := hr e y
  choose z hz using fun j => hl j e y
  refine ⟨n, ⟨r,z, y.gen x, iso, v.d, funext fun j => ?_⟩⟩
  exact ((congrArg _ (hz j)).trans (hw j)).symm

omit [SpreadKit] in
lemma Soft.shift (h : Soft X) (d : ℤ) : Soft (X.shift d) := h

omit [SpreadKit] in
lemma Soft.tensor (h : Soft X) (g : Soft Y) : Soft (X ⊗ Y) := by
  intro j
  change Smooth ((X.X j.1) ⊗ (Y.X j.2)).π
  have := h j.1
  have := g j.2
  exact inferInstanceAs (Smooth (Limits.pullback.fst (X.X j.1).π (Y.X j.2).π ≫ (X.X j.1).π))

section
variable [Nonempty (ModelQ k)]
variable {U V : Cell (SchFT k)}

/-- Choose jointly for suspension testing. -/
lemma Soft.seed_shift (h : Soft U) (i j d : ℤ) :
    ∃ (M : ModelQ k) (X : Cell (SchFT M)) (x : Fiber X M.inc),
      x.cell = U ∧ Seedable X i ∧ Seedable (X.shift d) j := by
  obtain ⟨M,X,x,rfl,hx⟩ := h.spread.exists
  obtain ⟨N,e,h₁,h₂⟩ := ((eventually_ge_atTop M).and
    ((hx.eventually_seed i).and ((hx.shift d).eventually_seed j))).exists
  let y := Fiber.std X (into e)
  exact ⟨_,_,y.gen x,rfl,h₁ e y,h₂ e (y.shift d)⟩

lemma Soft.seed_tensor (h : Soft U) (g : Soft V) (i j d : ℤ) :
    ∃ (M : ModelQ k) (X Y : Cell (SchFT M))
      (x : Fiber X M.inc) (y : Fiber Y M.inc),
      x.cell = U ∧ y.cell = V ∧ Seedable X i ∧ Seedable Y j ∧ Seedable (X ⊗ Y) d := by
  obtain ⟨M, ⟨X,x,rfl,hx⟩, Y,y,rfl,gy⟩ := (h.spread.and g.spread).exists
  obtain ⟨N,e,h₁,h₂,h₃⟩ := ((eventually_ge_atTop M).and
    ((hx.eventually_seed i).and ((gy.eventually_seed j).and
      ((hx.tensor gy).eventually_seed d)))).exists
  let u := Fiber.std X (into e)
  let v := Fiber.std Y (into e)
  exact ⟨_,_,_,u.gen x,v.gen y,rfl,rfl,h₁ e u,h₂ e v,h₃ e (u.tensor v)⟩

end

/-! ## The Tate normalization -/

omit [SpreadKit] in
private lemma gmSoft {L : Type} [Field L] :
    Soft (single (Gm L)) := fun _ => inferInstanceAs (Smooth (Gm L).π)

-- Split the fiberwise Tate column condition from its realization by
-- relative sections, to keep replay defeq small.
private def TateRange (X : Cell (SchFT ℚ)) : Prop :=
  let s := algebraMap ℚ ℂ
  ∀ v : X.Frames s 1 Unit, ∃ w : X.HD 1,
    Expresses MumfordTate.tateSys.P.val (fun _ => X.period s 1 w) v.bc

private lemma lift_tate {X : Cell (SchFT ℚ)}
    (r : BFrame X 1 Unit) (g : Soft X) (x : Fiber X (RingHom.id ℚ))
    (h : TateRange x.cell) :
    ∃ w, ∀ c : ℚ →+* ℂ, r.cols w c = MumfordTate.tateSys.P.val := by
  let s := algebraMap ℚ ℂ
  obtain ⟨d,hd⟩ := h (r.data s x)
  have hu : Function.Surjective (x.evalN 1) := (g.fromN s x 1).2.comp
    ((IsBC.iff_bijective_id _).mp (x.cart.eval_isBC_pullN (RingHom.Flat.id _) 1)).2
  obtain ⟨w,rfl⟩ := hu d
  refine ⟨fun _ => w, fun c => ?_⟩
  rw [Subsingleton.elim c (s.comp (RingHom.id ℚ)), r.cols_fiber s x]
  exact r.deduce _ x _ hd

variable [Gm.PeriodDlog]

omit [SpreadKit] in
private lemma tate_range : TateRange (single (Gm ℚ)) := by
  unfold TateRange
  intro s v
  let b := Gm.hbEquiv (Sp.pt s) ℚ (v.b ())
  refine ⟨b • Gm.dlogD ℚ, ⟨?_⟩⟩
  rintro ⟨⟩
  apply (Gm.hbEquiv (Sp.pt s) ℂ).injective
  rw [map_smulₛₗ, map_smul, Gm.PeriodDlog.hbEquiv_period, Fintype.sum_unique, map_smul]
  change s b * _ = tatePeriod * _
  rw [mul_comm]
  congr 1
  exact (Gm.hbEquiv_post _ s.toAddMonoidHom _).symm

private lemma tate_data :
    let X := single (Gm ℚ)
    ∃ (r : BFrame X 1 Unit), ∃ w, ∀ c : ℚ →+* ℂ, r.cols w c = MumfordTate.tateSys.P.val := by
  intro X
  obtain ⟨r⟩ := exists_BFrame X 1 Unit
    (fun c => (finrank_eq_card_basis (Gm.hbBasis c ℚ)).trans (Nat.card_eq_fintype_card.symm))
  exact ⟨r, lift_tate r gmSoft (Fiber.id X) tate_range⟩

lemma seed_gm (M : ModelQ k) :
    ∃ (X : Cell (SchFT M)) (x : Fiber X M.inc) (u : Seed X 1 Unit),
      x.cell = single (Gm k) ∧
      (∀ c : M →+* ℂ, u.Q c = MumfordTate.tateSys.P.val) ∧
      (∀ {L : Type} [Field L] (s : L →+* ℂ) (t : M →+* L) (g : Gauge s),
        u.r.gauge s t g = (GSys.lefschetz s).T g) := by
  obtain ⟨r,w,hw⟩ := tate_data
  let I := single (Gm ℚ)
  let z := Fiber.std I (algebraMap ℚ M)
  let q := r.restrict z.cart
  let v := fun j => z.π.pullN 1 (w j)
  have h (c : M →+* ℂ) : q.cols v c = MumfordTate.tateSys.P.val :=
    (r.cols_restrict w z c).trans (hw _)
  let y {L : Type} [Field L] (t : M →+* L) : Fiber z.cell t :=
    z.lift ⟨_, Gm.along _, Gm.isCart_along _⟩ t rfl
  let x := y M.inc
  obtain ⟨s⟩ := M.complex
  have hx := (gmSoft.std _).fromN s x 1
  have hb := (q.unit_cols_iff s x v).mp (by rw [h]; exact Units.isUnit _)
  refine ⟨_, x, ⟨q,v,x,hx,hb⟩, rfl,h,?_⟩
  intro L _ a t g
  rw [BFrame.gauge_fiber _ (y t), ← GSys.gsys_Gm a (q.fiber a (y t))]
  rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
