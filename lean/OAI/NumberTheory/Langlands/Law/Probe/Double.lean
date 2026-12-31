module

public import OAI.NumberTheory.Langlands.Law.Ladder
public import OAI.NumberTheory.Langlands.NFlag.Variance

/-! # Doubling probe tuples -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands
open Real NFlag
open scoped Ac

variable {A : Ac.{0}} [Abel A] [Measured A] {ι : Type}

def Probe.Nil (x : Probe A ι) : Prop :=
  ∀ i j, x.arr i ≫ₐ x.arr j = 0

def Probe.double (x : Probe A ι) : Probe A ι where
  obj := copies Bool x.obj
  pos := by simp [len_copies, x.pos]
  arr i := bipro.proj (fun _ => x.obj) false ≫ₐ x.arr i ≫ₐ bipro.incl (fun _ => x.obj) true

theorem Probe.nil_double (x : Probe A ι) : x.double.Nil := by
  intro i j
  simp [double, bipro.incl_proj_ne_seq _ (show true ≠ false by decide)]
  rfl

theorem Probe.value_double [Tensor A] [TensorMeasured A] [Fintype ι] (x b : Probe A ι) :
    x.double.value b = x.value b / 2 := by
  let p : Mor x.double.obj x.obj := bipro.proj (fun _ => x.obj) false
  let i : Mor x.obj x.double.obj := bipro.incl (fun _ => x.obj) true
  let f (y : Probe A ι) := ∑ j, y.arr j ⊗ₐ b.arr j
  have e : f x.double = (p ▷ₐ b.obj) ≫ₐ f x ≫ₐ (i ▷ₐ b.obj) := by
    unfold f
    rw [Mor.sum_seq, Mor.seq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tMap_seq_tMap, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]
    rfl
  have hp : (p ▷ₐ b.obj).Epic :=
    (tRight_exact _).map_epic (bipro.proj_epic (fun _ => x.obj) false)
  have hi : (i ▷ₐ b.obj).Monic :=
    (tRight_exact _).map_monic (bipro.incl_monic (fun _ => x.obj) true)
  change (len A).rk (f x.double) / (len A x.double.obj * len A b.obj) =
      (len A).rk (f x) / (len A x.obj * len A b.obj) / 2
  rw [e, (len A).rk_epic_seq hp, (len A).rk_seq_monic _ hi,
      show len A x.double.obj = 2* len A x.obj by simp [double, len_copies]]
  rw [mul_assoc, mul_comm 2, div_mul_eq_div_div]


end OAI.NumberTheory.Langlands.Law
