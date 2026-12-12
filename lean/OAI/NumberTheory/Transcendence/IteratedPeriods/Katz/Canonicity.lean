module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Transformation

/-! # Canonicity and literal summands of the Katz roof -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open AlgebraicGeometry CategoryTheory LogFam LogSch
variable {ι J : Type} [SmallCategory J] [Fintype ι]
  {E A : Type} [CommRing E] [CommRing A] [Algebra E A]
  {F : J ⥤ LogFam (units (Sp A))} {t : ι → A} {L M : Wall E F ι}

lemma ComputesConnection.descends (h : ComputesConnection E F t L) (k : ComputesConnection E F t M) :
    Roof.Descends L M.ab M.rel :=
  fun j z => ⟨_, _, h.exactness j z, (k.exactness j z).diff⟩

lemma ComputesConnection.map (h : ComputesConnection E F t L) (k : ComputesConnection E F t M) :
    ∃ u : L.K.Hom M.K, L.p = M.p.comp u ∧ ∀ i, L.q i = (M.q i).comp u := by
  classical
  let d := h.descends k
  refine ⟨d.hom, by_eval ?_, fun i => by_eval ?_⟩
  all_goals
    intro j z n x
    have s := h.exactness j z
    have s' := k.exactness j z
    erw [eval_comp]
    induction x using d.generators
  · simp [*]
  · erw [d.hom_ab, s.p_ab, s'.p_ab]
  · rw [d.hom_rel, s.p_rel, s'.p_rel]
  · simp [*]
  · erw [d.hom_ab, s.q_ab, s'.q_ab]
  · rw [d.hom_rel, s.q_rel, s'.q_rel]

/-- Connecting operator is independent of roof witness. -/
lemma ComputesConnection.unique (h : ComputesConnection E F t L) (k : ComputesConnection E F t M)
    (W : Cell J) (d x y) (e : L.p.hcell W d x = M.p.hcell W d y) i :
    (L.q i).hcell W d x = (M.q i).hcell W d y := by
  obtain ⟨u, p, q⟩ := h.map k
  have eq : u.hcell W d x = y := by
    apply (k.iso W d).1
    rw [p] at e
    exact (DFunLike.congr_fun (Coeffs.Hom.hcell_comp M.p u W d) x).symm.trans e
  rw [q i, ← eq]
  exact DFunLike.congr_fun (Coeffs.Hom.hcell_comp (M.q i) u W d) x

namespace Roof
variable {S : Sites.{0} J} {X Y : Coeffs.{0,0} S} (R : Roof ι X Y)

/-- First summand. -/
abbrev first := ker (Pi.lift _ R.q)

/-- Second summand. -/
abbrev second (_R : Roof ι X Y) := Pi.obj fun _ : ι => Y

/-- A map of coefficients at two fixed degrees. -/
structure Row (n m : ℤ) (X Y : Coeffs.{0,0} S) where
  f (j z) : (atC X j z).E n →+ (atC Y j z).E m
  map (j) : ((X.obj j).sheets n).Map ((Y.obj j).sheets m) (fun z => f j z)
  commute {j k} (e : j ⟶ k) (z y) :
    (Y.atPt e z).f m (f k (S.map e z) y) = f j z ((X.atPt e z).f n y)

/-- Literal diagram witnesses for the maps in the cone description. -/
def Literal : Prop :=
  (∃ f : X.Hom R.first.cx, R.first.ι.comp f = R.ab) ∧
  (∃ r : Graded R.second R.K,
    ∀ j z n y, r.f j z n y = SplitExtension.lift (fun i => (R.rel i).f j z) y) ∧
  (∀ {n m} (e : n+1=m), ∃ i : Row n m R.second R.first.cx,
    ∀ j z y, eval R.first.ι j z m (i.f j z y) = SplitExtension.j (fun i => (R.rel i).f j z) e y)

def inc : Graded R.second R.K where
  f j z n := {
    toFun := fun y => SplitExtension.lift (fun i => (R.rel i).f j z) y
    map_zero' := by change ∑ i, (R.rel i).f j z n 0 = 0; simp
    map_add' := by
      intro x y; change ∑ i, (R.rel i).f j z n (x i + y i) = _
      simp [SplitExtension.lift, Finset.sum_add_distrib] }
  map j n U x hx := by
    have g := @both_map _ _ _ _ _ _ _ _ R.ab R.rel j n U (fun z t => (0, x z t))
      ⟨Sheets.good_zero _ _, hx⟩
    simp only [both_eq,map_zero,zero_add] at g
    exact g
  commute {j k} e z n y := by
    change (R.K.atPt e z).f n (SplitExtension.lift (fun i => (R.rel i).f k (S.map e z)) y) =
      SplitExtension.lift (fun i => (R.rel i).f j z) ((R.second.atPt e z).f n y)
    simp only [SplitExtension.lift,map_sum,Graded.commute]
    rfl

def j0 {n m} (u : n+1=m) : Row n m R.second R.K where
  f j z := (R.inc.f j z m).comp ((atC R.second j z).d u) -
    ((atC R.K j z).d u).comp (R.inc.f j z n)
  map j U x hx := by
    simp only [sub_eq_add_neg]
    exact Sheets.Additive.add inferInstance (R.inc.map j m ((R.second.obj j).d_map u hx))
      (Sheets.Additive.neg inferInstance ((R.K.obj j).d_map u (R.inc.map j n hx)))
  commute e z y := by
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.coe_comp,Function.comp_apply,map_sub]
    rw [← (R.K.atPt e z).comm, (R.second.atPt e z).comm, R.inc.commute, R.inc.commute]

lemma literal
    (h : ∀ j z, ∃ π w, SplitExtension π w (point R.p j z) (fun i => point (R.q i) j z)
      (point R.ab j z) (fun i => (R.rel i).f j z)) :
    R.Literal := by
  refine ⟨?_, ⟨R.inc, fun _ _ _ _ => rfl⟩, ?_⟩
  · let g := kerGr (Pi.lift _ R.q) (grade R.ab) (fun j z n x => by
      obtain ⟨_,_,s⟩ := h j z
      exact funext fun i => s.q_ab i n x)
    exact ⟨hom g (fun j z _ _ e x => Subtype.ext ((point R.ab j z).comm e x)), rfl⟩
  · intro n m u
    let f : Row n m R.second R.first.cx := {
      f := fun j z => {
        toFun := fun y => ⟨(R.j0 u).f j z y, by
          obtain ⟨_,_,s⟩ := h j z
          exact funext ((s.exact u _).mp ⟨y, rfl⟩).2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
      map := fun j _ _ hx => (R.j0 u).map j hx
      commute := fun e z y => Subtype.ext ((R.j0 u).commute e z y) }
    exact ⟨f, fun _ _ _ => rfl⟩

end Roof

lemma ComputesConnection.literal (h : ComputesConnection E F t L) : Roof.Literal L :=
  Roof.literal L (fun j z => ⟨_, _, h.exactness j z⟩)

end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
