module

public import OAI.NumberTheory.Langlands.LawObservations
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.PiCat
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Checks commute with adding and scaling charts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.BiChart

open CategoryTheory.Langlands

open scoped Ac

variable {A B C D : Ac.{0}} (P : BiChart C D)

@[instance_reducible] def map (P : BiChart C D) (F : AF D A) : BiChart C A :=
  ⟨fun X => F (P.tail X), fun X => F (P.head X), fun f => F.map (P.arr f)⟩

def add (P Q : BiChart C A) : BiChart C A :=
  ⟨fun X => bip (P.tail X) (Q.tail X),
   fun X => bip (P.head X) (Q.head X),
   fun f => bip.map (P.arr f) (Q.arr f)⟩

variable [Tensor A] [Abel A] [Measured A]

/-- For a general coefficient action `H`, checks measure a specific arrow,
uniformly in the evaluation functor. -/
theorem eval_linear_map (H : BiAF D B D) (k : Check C B) :
    ∃ X Y : D, ∃ f : Mor X Y,
      ∀ (F : AF D A) (j : AF B A),
        BiAI ((tensorBi A).pre F j) (H.post F) →
        (P.map F).eval j k = (len A).rk (F.map f) := by
  cases k <;> simp only [eval, map]
  case tail X => exact ⟨_,_,aid (P.tail X),by simp⟩
  case head X => exact ⟨_,_,aid (P.head X),by simp⟩
  case identity X => exact ⟨_,_,P.arr (aid X),fun _ _ _ => rfl⟩
  case add f g => exact ⟨_,_,P.arr (f+g) - (P.arr f + P.arr g),by simp⟩
  case comp X Y Z f g =>
    refine ⟨_,_,bip.desc (bip.lift (P.arr (aid Y)) (P.arr g))
      (bip.lift (P.arr f) (P.arr (f ≫ₐ g))),fun F _ _ => ?_⟩
    symm
    apply (len A).respectsSplit.sq (F.bipIso ..) (F.bipIso ..)
    symm
    rw [IsoA.hom_seq_eq_iff, ← Mor.seq_assoc, F.bipIso_desc, bip.desc_seq,
      F.bipIso_lift, F.bipIso_lift]
  case test t =>
    refine ⟨_,_,Fmt.pair H (P.fmt t.left) t.right,fun _ _ e => ?_⟩
    rw [Fmt.map_pair]
    exact (len A).respectsSplit.sq _ _ (Fmt.pair_biAI e (P.fmt t.left) t.right)

theorem eval_left [TensorMeasured A] (P : BiChart C A) (j : AF B A) (W : A)
    (k : Check C B) :
    (P.map (tLeft W)).eval j k = len A W * P.eval j k := by
  let H := (tensorBi A).pre (AF.id A) j
  obtain ⟨X,Y,f,h⟩ := P.eval_linear_map (A := A) H k
  have hm : P.eval j k = (len A).rk f := h (AF.id A) j
    ⟨fun _ _ => .refl _,fun _ _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩
  rw [hm, h, (tLeft_scales W).rk_mul]
  exact ⟨fun _ _ => tAssoc W _ _,fun f g => tAssoc_nat (aid W) f (j.map g)⟩

omit [Abel A] [Measured A] in
theorem bip_right_nat {X X' Y Y' Z Z' : A}
    (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    (bip.map f g ⊗ₐ h) ≫ₐ ((tRight Z').bipIso X' Y').hom =
      ((tRight Z).bipIso X Y).hom ≫ₐ bip.map (f ⊗ₐ h) (g ⊗ₐ h) := by
  apply bip.ext_in
  · rw [Mor.seq_assoc, AF.bipIso_hom_fst, Mor.seq_assoc, bip.map_fst,
      AF.bipIso_hom_fst_seq]
    change _ ≫ₐ bip.fst ▷ₐ Z' = bip.fst ▷ₐ Z ≫ₐ _
    simp [tMap_seq_tMap]
  · rw [Mor.seq_assoc, AF.bipIso_hom_snd, Mor.seq_assoc, bip.map_snd,
      AF.bipIso_hom_snd_seq]
    change _ ≫ₐ bip.snd ▷ₐ Z' = bip.snd ▷ₐ Z ≫ₐ _
    simp [tMap_seq_tMap]

theorem eval_add (P Q : BiChart C A) (j : AF B A) (k : Check C B) :
    (P.add Q).eval j k = P.eval j k + Q.eval j k := by
  let Z := Ac.pi fun _ : Bool => A
  let H := (tensorBi Z).pre (AF.id Z) (AF.pi fun _ => j)
  let pair : Bool → BiChart C A := fun b => cond b Q P
  let R : BiChart C Z := {
    tail := fun X => Ac.piObj fun b => (pair b).tail X
    head := fun X => Ac.piObj fun b => (pair b).head X
    arr := fun f => Ac.piMor fun b => (pair b).arr f }
  obtain ⟨X,Y,f,h⟩ := R.eval_linear_map (A := A) H k
  have side (b) : (pair b).eval j k = (len A).rk (f.coord b) :=
    h (Ac.eval _ b) j ⟨fun _ _ => .refl _, fun _ _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩
  let G : AF Z A := {
    obj := fun X => bip (X false) (X true)
    map := fun f => bip.map (f.coord false) (f.coord true)
    map_aid := fun _ => bip.map_aid _ _
    map_seq := fun _ _ => (bip.map_seq_map ..).symm
    map_add := fun _ _ => by
      apply bip.ext_in <;> simp [Mor.add_seq, Mor.seq_add] }
  calc
    _ = (len A).rk (bip.map (f.coord false) (f.coord true)) :=
      h G j ⟨fun _ b => (tRight (j b)).bipIso _ _,
        fun g l => bip_right_nat (g.coord false) (g.coord true) (j.map l)⟩
    _ = _ := by rw [Length.rk_map, ← side, ← side]; rfl

theorem in_range_add {j : AF B A} {x y : Check C B → ℝ}
    (hx : x ∈ Set.range fun P : BiChart C A => P.eval j)
    (hy : y ∈ Set.range fun P : BiChart C A => P.eval j) :
    x+y ∈ Set.range fun P : BiChart C A => P.eval j := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  exact ⟨P.add Q,funext (P.eval_add Q j)⟩

variable [TensorMeasured A] [AllLengths A]

theorem in_range_smul {j : AF B A} {x : Check C B → ℝ}
    (hx : x ∈ Set.range fun P : BiChart C A => P.eval j)
    {c : ℝ} (h : 0 ≤ c) :
    c • x ∈ Set.range fun P : BiChart C A => P.eval j := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨W,hW⟩ := AllLengths.exists_len (C := A) _ h
  rw [← hW]
  exact ⟨P.map (tLeft W),funext (P.eval_left j W)⟩

theorem in_range_sum (j : AF B A) {ι : Type*} (s : Finset ι) (P : ι → BiChart C A) :
    (∑ i ∈ s, (P i).eval j) ∈ Set.range fun P : BiChart C A => P.eval j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let Q : BiChart C A := ⟨fun _ => tUnit A,fun _ => tUnit A,fun _ => 0⟩
    rw [Finset.sum_empty, show (0 : Check C B → ℝ) = (0 : ℝ) • Q.eval j from
      funext fun _ => (zero_mul _).symm]
    exact in_range_smul ⟨Q,rfl⟩ le_rfl
  | insert i _ h ih =>
    rw [Finset.sum_insert h]
    exact in_range_add ⟨_,rfl⟩ ih

end OAI.NumberTheory.Langlands.Law.BiChart


namespace OAI.NumberTheory.Langlands.Law

variable {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A] {L M : TLaw C A}

theorem Realizable.closed_add (h : Realizable L) (k : Realizable M) : Realizable (L+M) := by
  let S := Set.range fun P : BiChart C A => P.eval (AF.id A)
  have mp : Set.MapsTo (fun x => x.1+x.2) (S ×ˢ S) S :=
    fun _ h => BiChart.in_range_add h.1 h.2
  have hm : (L.target,M.target) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨h,k⟩
  rw [Realizable, show (L+M).target = L.target + M.target from
    funext fun k => by cases k <;> first | rfl | exact (add_zero _).symm]
  exact mp.closure (continuous_fst.add continuous_snd) hm

theorem Realizable.closed_smul [TensorMeasured A] [AllLengths A]
    (h : Realizable L) {c : ℝ} (hc : 0 ≤ c) : Realizable (c • L) := by
  let S := Set.range fun P : BiChart C A => P.eval (AF.id A)
  have mp : Set.MapsTo (c • ·) S S := fun _ h => BiChart.in_range_smul h hc
  rw [Realizable, show (c • L).target = c • L.target from
    funext fun k => by cases k <;> first | rfl | exact (mul_zero _).symm]
  exact mp.closure (continuous_pi fun _ => continuous_const.mul (continuous_apply _)) h

end OAI.NumberTheory.Langlands.Law

