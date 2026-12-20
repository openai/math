module

public import OAI.NumberTheory.ShaAV.MX.Path.AdmArc
public import OAI.NumberTheory.ShaAV.MX.Path.ArcGroup
public import OAI.NumberTheory.ShaAV.Inf.ActGroup

/-!
# Group operations on admissible arcs
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness

namespace SAV.PV.Inf

variable [AdmKit] {K : Amb} [NumberField K] {σ : Type} [Finite σ]

section
variable {X Y : PV} {p : X.Arc σ} {f : X → ℂ}

lemma Adm.eval (hp : p.Adm K) (h : X.Defined K)
    (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x)) :
    SAV.Adm K (p.eval f) :=
  hp.eval_of_rat _ (hp.rat.eval h hf)

lemma Adm.form (hp : p.Adm K) (h : X.Defined K)
    (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x)) (n : ℕ) :
    SAV.Adm K (p.form n f) :=
  hp.form_of_rat _ _ (hp.rat.form h hf n)

lemma Adm.push_of_rat (hp : p.Adm K) {φ : X → Y} (h : X.Reg Y φ)
    (hr : (p.push h).Rat K) : (p.push h).Adm K :=
  ⟨fun i => hp.eval_of_rat _ (hr i)⟩

end

variable {X : AV} {p q : X.Arc σ}

lemma adm_zero (hX : X.Defined K) : (0 : X.Arc σ).Adm K :=
  adm_lift hX.rat_zero

lemma Adm.add (hp : p.Adm K) (hq : q.Adm K) (h : X.Defined K) : (p+q).Adm K :=
  (hp.pair hq).push_of_rat X.reg_add (hp.rat.add hq.rat h)


lemma Adm.neg (hp : p.Adm K) (h : X.Defined K) : (-p).Adm K :=
  hp.push_of_rat X.reg_neg (hp.rat.neg h)

variable (σ) in
@[expose] def admGroup (h : X.Defined K) : AddSubgroup (X.Arc σ) where
  carrier := {p | p.Adm K}
  add_mem' hp hq := Adm.add hp hq h
  zero_mem' := adm_zero h
  neg_mem' hp := Adm.neg hp h

lemma Adm.sub (hp : p.Adm K) (hq : q.Adm K) (h : X.Defined K) : (p-q).Adm K :=
  (admGroup σ h).sub_mem hp hq

lemma Adm.nsmul (hp : p.Adm K) (n : ℕ) (h : X.Defined K) : (n • p).Adm K :=
  (admGroup σ h).nsmul_mem hp n

lemma Adm.zsmul (hp : p.Adm K) (n : ℤ) (h : X.Defined K) : (n • p).Adm K :=
  (admGroup σ h).zsmul_mem hp n

lemma adm_sum {ι : Type*} {s : Finset ι} {p : ι → X.Arc σ}
    (h : X.Defined K) (hp : ∀ i ∈ s, (p i).Adm K) :
    (∑ i ∈ s, p i).Adm K :=
  (admGroup σ h).sum_mem hp

end SAV.PV.Inf
