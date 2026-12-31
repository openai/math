module

public import OAI.NumberTheory.Langlands.Study.StudyWitt
public import OAI.ArithmeticGeometry.Langlands.TeichCp

/-!
# Regular Witt functions, algebra structure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Study

open ArithmeticGeometry.Langlands

open BLine Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable (S : Study (Tilt p (Cp p))) (V : Set (BLine (Tilt p (Cp p))))

/-- Integral regular scalar functions. -/
def intReg : Subring (K → unitBall K) :=
  (S.reg V).toSubring.comap (RingHom.pi (fun z ↦ (unitBall K).subtype.comp
    (Pi.evalRingHom _ z)))

theorem mem_intReg (f : K → unitBall K) :
    f ∈ S.intReg V ↔ S.RegOn V (fun z ↦ (f z : K)) := Iff.rfl

def intEval (z : K) : S.intReg V →+* unitBall K :=
  (Pi.evalRingHom _ z).comp (S.intReg V).subtype

def wittFamily : WittVector p (S.intReg V) →+* (K → A) :=
  RingHom.pi (fun z ↦ WittVector.map (S.intEval V z))

theorem wittFamily_coeff (w : WittVector p (S.intReg V)) (z : K) (i) :
    (S.wittFamily V w z).coeff i = (w.coeff i).val z := by
  exact WittVector.map_coeff _ ..

theorem wRegOn_iff_mem (f : K → A) : S.WRegOn V f ↔ f ∈ (S.wittFamily V).range := by
  constructor
  · intro h
    refine ⟨WittVector.mk p (fun i ↦ ⟨fun z ↦ (f z).coeff i, h i⟩), ?_⟩
    funext z
    ext1 i
    rw [wittFamily_coeff]
    rfl
  · rintro ⟨w, rfl⟩ i
    simp only [wittFamily_coeff]
    exact (w.coeff i).property

variable {S V}


variable {f g : Tilt p (Cp p) → AinfC p}

theorem WRegOn.mono (hf : S.WRegOn V f) {U} (h : U ⊆ V) : S.WRegOn U f :=
  fun n ↦ (hf n).mono h

theorem WRegOn.congr (hf : S.WRegOn V f) (hV : V ⊆ S.region) (eq : ∀ x ∈ V, f =ᶠ[x.cn] g) :
    S.WRegOn V g :=
  fun n ↦ (hf n).congr hV (fun x hx ↦ (eq x hx).mono (fun _ h ↦ by beta_reduce; rw [h]))

theorem wRegOn_const (a : A) : S.WRegOn V (fun _ ↦ a) :=
  fun _ ↦ regOn_const _

/-- Subalgebra of regular Witt functions. -/
def wReg (S : Study K) (V : Set (BLine K)) : Subalgebra A (K → A) where
  carrier := {f | S.WRegOn V f}
  add_mem' {f g} := by
    change S.WRegOn V _ → S.WRegOn V _ → S.WRegOn V _
    simp only [wRegOn_iff_mem]
    exact fun hf hg ↦ add_mem hf hg
  mul_mem' {f g} := by
    change S.WRegOn V _ → S.WRegOn V _ → S.WRegOn V _
    simp only [wRegOn_iff_mem]
    exact fun hf hg ↦ mul_mem hf hg
  algebraMap_mem' a := wRegOn_const a

theorem mem_wReg : f ∈ S.wReg V ↔ S.WRegOn V f := Iff.rfl

theorem WRegOn.mem (h : S.WRegOn V f) : f ∈ S.wReg V := h

theorem WRegOn.add (hf : S.WRegOn V f) (hg : S.WRegOn V g) :
    S.WRegOn V (fun z ↦ f z + g z) := add_mem hf.mem hg.mem

theorem WRegOn.sub (hf : S.WRegOn V f) (hg : S.WRegOn V g) :
    S.WRegOn V (fun z ↦ f z - g z) := sub_mem hf.mem hg.mem

theorem WRegOn.mul (hf : S.WRegOn V f) (hg : S.WRegOn V g) :
    S.WRegOn V (fun z ↦ f z * g z) := mul_mem hf.mem hg.mem

theorem WRegOn.neg (hf : S.WRegOn V f) : S.WRegOn V (fun z ↦ -f z) := neg_mem hf.mem

theorem WRegOn.pow (hf : S.WRegOn V f) (n : ℕ) : S.WRegOn V (fun z ↦ f z ^ n) := pow_mem hf.mem _

theorem wRegOn_sum {ι : Type*} {s : Finset ι} {a : ι → K → A}
    (h : ∀ i ∈ s, S.WRegOn V (a i)) : S.WRegOn V (fun z ↦ ∑ i ∈ s, a i z) := by
  simpa only [← Finset.sum_apply, mem_wReg] using
    sum_mem (fun i hi ↦ (h i hi).mem)

theorem wRegOn_prod {ι : Type*} {s : Finset ι} {a : ι → K → A}
    (h : ∀ i ∈ s, S.WRegOn V (a i)) : S.WRegOn V (fun z ↦ ∏ i ∈ s, a i z) := by
  simpa only [← Finset.prod_apply, mem_wReg] using
    prod_mem (fun i hi ↦ (h i hi).mem)

theorem RegOn.teichmuller {a : K → unitBall K} (h : S.RegOn V (fun z ↦ (a z : K))) :
    S.WRegOn V (fun z ↦ WittVector.teichmuller p (a z)) := by
  intro n
  cases n with
  | zero => simpa
  | succ n => simpa using (regOn_const (S := S) (V := V) (0 : K))

theorem RegOn.cpTeich {a : K → K} (h : S.RegOn V a) (hV : V ⊆ S.region)
    (hb : ∀ x ∈ V, ∀ᶠ z in x.cn, ‖a z‖ ≤ 1) :
    S.WRegOn V (fun z ↦ cpTeich (a z)) := by
  let b (z : K) : unitBall K := if h : ‖a z‖ ≤ 1 then ⟨a z, h⟩ else 0
  have hb' : S.RegOn V (fun z ↦ (b z : K)) := h.congr hV (by
    intro x hx
    filter_upwards [hb x hx] with z hz
    simp only [b, hz, ↓reduceDIte])
  refine hb'.teichmuller.congr hV ?_
  intro x hx
  filter_upwards [hb x hx] with z hz
  simp only [b, hz, ↓reduceDIte, cpTeich_eq hz]

end OAI.NumberTheory.Langlands.Study
