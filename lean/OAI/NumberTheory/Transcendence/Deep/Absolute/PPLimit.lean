module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPDR
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec
public import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt

/-! Assembling comparison maps from relations, at all filtration lengths. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave PP Cell

abbrev System := ∀ (p : ℕ) [Fact p.Prime],
  (DSeries p).coh.Rel (periods p)

namespace System

variable {p : ℕ} [Fact p.Prime]
    {X Y : Cell (Sch p)} {i j k : ℤ}

abbrev Target (X : Cell (Sch p)) (i : ℤ) := BDPlus p ⊗[ℚ_[p]] X.ET p i

abbrev proj (L : ℕ) : Target X i →ₗ[ℚ_[p]] TC p L ⊗[ℚ_[p]] X.ET p i :=
  tensorCoeff (BPos.proj L)

def Limit (s : System) (x : X.HD i) (y : Target X i) : Prop :=
  ∀ L, s p L X i x (proj L y)

def comparison (s : System) : PP :=
  fun _ _ _ _ x => Classical.epsilon (Limit s x)

structure Sound (s : System) : Prop where
  finite (p : ℕ) [Fact p.Prime] (X : Cell (Sch p)) (i : ℤ) :
    Module.Finite ℚ_[p] (X.ET p i)
  good (p : ℕ) [Fact p.Prime] :
    Good (dAct p).ops (periodsOps p) (s p)

namespace Sound

variable {s : System} {L K : ℕ}

lemma res (h : Sound s) (u : (K : ℕ∞) ≤ L)
    (g : GQp p) (f : Along X Y (Sp.map g.toRingHom)) {x y}
    (r : s p L Y i x y) :
    s p K X i (f.pullD i x)
      (tensorCoeff (BT.lower u) (tensorCoeff (BT.map p _ (galInt g))
        ((f.pullET p i).baseChange _ y))) :=
  (h.good p).res u g f r

lemma vertical (h : Sound s) (u : (K : ℕ∞) ≤ L)
    (f : X ⟶ Y) {x y} (r : s p L Y i x y) :
    s p K X i (pullD i f x)
      (tensorCoeff (BT.lower u) ((pullETX (SFT.forget _) p i f).baseChange _ y)) := by
  have a := h.res u 1 ((Along.vert f).cast Sp.map_id.symm) r
  have e : BT.map p L (galInt 1) = AlgHom.id ℚ_[p] (TC p L) :=
    AlgHom.ext fun x => by rw [galInt_one,BT.map_id]; rfl
  have d : (((Along.vert f).cast (u' := Sp.map (1 : GQp p).toRingHom)
      Sp.map_id.symm).pullD i x) = pullD i f x :=
    DFunLike.congr_fun (Along.pullD_vert f i) x
  rw [d, e, tensorCoeff_id, Along.pullET] at a
  erw [Along.pullEtTower_cast, Along.pullEtTower_vert] at a
  exact a

lemma lower (h : Sound s) (u : (K : ℕ∞) ≤ L) {x y} (r : s p L X i x y) :
    s p K X i x (tensorCoeff (BT.lower u) y) := by
  simpa using h.vertical u (𝟙 X) r

lemma functional (h : Sound s) : Functional (Limit s (X := X) (i := i)) where
  «exists» x := by
    let := h.finite p X i
    choose y hy using fun L => ((h.good p).func L X i).exists x
    obtain ⟨t,ht⟩ := tensorProj_limit y (fun L K u =>
      ((h.good p).func K X i).unique (h.lower u (hy L)) (hy K))
    exact ⟨t,fun L => (ht L).symm ▸ hy L⟩
  unique a b := tensorProj_ext fun L => ((h.good p).func L X i).unique (a L) (b L)
  add a b L := by rw [map_add]; exact ((h.good p).func L X i).add (a L) (b L)

lemma limit (h : Sound s) (x : X.HD i) :
    Limit s x (comparison s p X i x) :=
  Classical.epsilon_spec (h.functional.exists x)

lemma eq (h : Sound s) {x : X.HD i} {y} (r : Limit s x y) :
    comparison s p X i x = y :=
  h.functional.unique (h.limit x) r

lemma trunc (h : Sound s) {x t} (r : s p L X i x t) :
    (comparison s).trunc L x = t :=
  ((h.good p).func L X i).unique (h.limit x L) r

private lemma lower_self :
    BT.lower (le_refl (L : ℕ∞)) = AlgHom.id ℚ_[p] (TC p L) :=
  AlgHom.ext (fun x => BT.lower_self x)

lemma core (h : Sound s) : (comparison s).Core where
  add x y := h.eq (h.functional.add (h.limit x) (h.limit y))
  pull f x := h.eq (fun L => by
    rw [proj,tensorCoeff_baseChange]
    have := h.vertical le_rfl f (h.limit x L)
    rw [lower_self, tensorCoeff_id] at this
    exact this)
  shift e x := h.eq (fun L => by
    rw [proj,tensorCoeff_baseChange]
    exact (h.good _).shift e (h.limit x L))
  along g f x := h.eq (fun L => by
    rw [proj,tensorCoeff_proj_act,tensorCoeff_baseChange]
    have := h.res le_rfl g f (h.limit x L)
    rw [lower_self,tensorCoeff_id] at this
    exact this)

end Sound

structure Correct (s : System) : Prop extends Sound s where
  fil {p : ℕ} [Fact p.Prime] {X : Cell (Sch p)} {i : ℤ}
      (L : ℕ) {x} (hx : x ∈ X.FD i L) : s p L X i x 0
  tate {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (L : ℕ) :
    s p L _ _ (Gm.dlogD (Qpbar p)) (pay L
      ((-PD.t L ⊤ (tateCycloAt p ι)) ⊗ₜ[ℤ_[p]] Gm.kummerZ ι p))

lemma Correct.weak {s : System} (h : Correct s) : (comparison s).Weak where
  toCore := h.core
  cross e x y := h.eq (fun L => by
    rw [proj,tensorCoeff_tensorPair]
    exact (h.good _).cross e (h.limit x L) (h.limit y L))
  filtered {p} _ {X i} e L _ hx := by
    let := h.finite p X i
    exact (tensorProj_fil e L _).mp (h.trunc (h.fil L hx))
  tate {p} _ ι := h.eq (fun L => by
    rw [proj,tensorCoeff_tmul,map_neg,BPos.proj_t]
    have := h.tate ι L
    rw [pay_tmul,map_neg,inc_t] at this
    exact this)

end System
end OAI.NumberTheory.Transcendence.Deep.Period
