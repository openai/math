module

public import OAI.NumberTheory.Langlands.Harmonic.Model
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Pair
public import OAI.NumberTheory.Langlands.Arena.Forms

/-!
# Coordinates in model degree two
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena PTensor HeckeLFunctions

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

variable {n : ℕ}

def vacant (A : Arena) : H.unary.Hom A :=
  (A.ofScalar (RingHom.id ℂ)).comp H.q.augHom

lemma vacant_apply (A : Arena) (x) :
    H.vacant A x = H.q.aug x • (1:A) := rfl

/-- Restrict to a single leg. -/
def oneLeg (i : Fin n) : (H.R n).Hom H.unary :=
  fromPow (fun j => if j = i then SHom.id _ else H.vacant _)

/-- Restrict to a pair. -/
def twoLeg (p : PairIdx n) : (H.R n).Hom (H.R 2) :=
  fromPow (fun k => if k = p.i then left _ _
    else if k = p.j then right _ _
    else H.vacant _)

lemma oneLeg_leg (i j : Fin n) (x) :
    H.oneLeg i (H.unary.leg j x) =
      if j = i then x else H.q.aug x • (1:H.unary) := by
  rw [oneLeg,fromPow_leg]; split <;> rfl

lemma twoLeg_leg (p : PairIdx n) (k : Fin n) (x) :
    H.twoLeg p (H.unary.leg k x) =
      if k = p.i then left _ _ x else if k = p.j then right _ _ x
      else H.q.aug x • (1:H.R 2) := by
  rw [twoLeg,fromPow_leg]
  split
  · rfl
  · split <;> rfl

/-- Orientation coordinate. -/
def oneCoord (i : Fin n) : H.R n →L[ℂ] ℂ :=
  H.q.top.comp (H.oneLeg i).L

/-- Mixed tensor coordinate. -/
def twoCoord (p : PairIdx n) : H.R n →L[ℂ] H ⊗π[ℂ] H :=
  (Arena.lift ((tmul ℂ).bilinearComp H.q.mid H.q.mid)).comp (H.twoLeg p).L

lemma oneCoord_apply (i : Fin n) (x) : H.oneCoord i x = H.q.top (H.oneLeg i x) := rfl

lemma twoCoord_of_box {p : PairIdx n} {a x y} (h : H.twoLeg p a = box x y) :
    H.twoCoord p a = H.q.mid x ⊗πₜ[ℂ] H.q.mid y := by simp [twoCoord,h]

lemma oneCoord_leg (i j : Fin n) (x) :
    H.oneCoord i (H.unary.leg j x) = if j = i then H.q.top x else 0 := by
  rw [oneCoord_apply,oneLeg_leg]; split <;> simp

lemma twoCoord_leg (p : PairIdx n) (i) (x) :
    H.twoCoord p (H.unary.leg (n := n) i x) = 0 := by
  simp only [twoCoord,ContinuousLinearMap.comp_apply,SHom.L_coe,twoLeg_leg]
  split
  · simp [left_apply]
  split
  · simp [right_apply]
  · rw [map_smul, show (1:H.R 2) = box 1 1 from rfl, lift_box]; simp

lemma oneCoord_e (i j : Fin n) :
    H.oneCoord i (H.e j) = if j = i then 1 else 0 := H.oneCoord_leg ..

lemma twoCoord_e (p : PairIdx n) (j : Fin n) : H.twoCoord p (H.e j) = 0 :=
  H.twoCoord_leg ..

/-- Insert a mixed tensor. -/
def mixed (p : PairIdx n) : H ⊗π[ℂ] H →L[ℂ] H.R n :=
  PTensor.lift ((H.R n).mul.bilinearComp (H.formR p.i) (H.formR p.j))

lemma mixed_tmul (p : PairIdx n) (u v) :
    H.mixed p (u ⊗πₜ[ℂ] v) = H.formR p.i u * H.formR p.j v := by simp [mixed]

lemma homog_mixed (p : PairIdx n) (t) :
    (H.R n).gr.Homog 2 (H.mixed p t) := by
  induction t with
  | closed => exact ((H.R n).gr.isClosed 2).preimage (H.mixed p).continuous
  | tmul u v =>
    rw [mixed_tmul]
    exact (H.R n).homog_mul (H.homog_formR _ _) (H.homog_formR _ _)
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

lemma oneCoord_mixed (i : Fin n) (p : PairIdx n) (t) :
    H.oneCoord i (H.mixed p t) = 0 := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) continuous_const
  | tmul u v =>
    rw [mixed_tmul,formR_apply,formR_apply,oneCoord_apply,map_mul,oneLeg_leg,oneLeg_leg]
    by_cases hi : p.i = i
    · subst i; simp [Ne.symm p.ne]
    · simp [hi]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]

lemma twoLeg_form_zero (p : PairIdx n) {k} (hi : k ≠ p.i) (hj : k ≠ p.j) (u) :
    H.twoLeg p (H.formR k u) = 0 := by simp [formR_apply,twoLeg_leg,hi,hj]

lemma twoCoord_mixed (p r : PairIdx n) (t) :
    H.twoCoord p (H.mixed r t) = if r = p then t else 0 := by
  by_cases h : r = p
  · subst r; rw [ite_eq_left rfl]
    induction t with
    | closed => exact isClosed_eq (by fun_prop) continuous_id'
    | tmul u v =>
      rw [H.twoCoord_of_box (x := H.q.form u) (y := H.q.form v)]
      · simp
      rw [mixed_tmul,map_mul,formR_apply,formR_apply,twoLeg_leg,twoLeg_leg]
      simp [p.ne.symm]
      exact left_right ..
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  · have ht : H.twoLeg p (H.mixed r t) = 0 := by
      induction t with
      | closed => exact isClosed_eq ((map_continuous _).comp (H.mixed r).continuous) continuous_const
      | tmul u v =>
        have hn : r.i ≠ p.i ∨ r.j ≠ p.j := not_and_or.mp (fun e => h (PairIdx.ext e.1 e.2))
        have := r.lt; have := p.lt
        have : (r.i ≠ p.i ∧ r.i ≠ p.j) ∨ (r.j ≠ p.i ∧ r.j ≠ p.j) := by omega
        rw [mixed_tmul,map_mul]
        rcases this with ⟨hi,hj⟩|⟨hi,hj⟩
        · rw [twoLeg_form_zero _ _ hi hj,zero_mul]
        · rw [twoLeg_form_zero _ _ hi hj,mul_zero]
      | add _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
    simp [twoCoord,ht,h]


abbrev Pairs (n : ℕ) := (Fin n → ℂ) × (PairIdx n → H ⊗π[ℂ] H)

/-- Reading coordinates. -/
def observeR (n) : H.R n →L[ℂ] H.Pairs n :=
  (ContinuousLinearMap.pi H.oneCoord).prod (ContinuousLinearMap.pi H.twoCoord)

/-- Decoding coordinates. -/
def realizeR (n) : H.Pairs n →L[ℂ] H.R n :=
  (∑ i, (ContinuousLinearMap.proj i).smulRight (H.e i)).comp (.fst _ _ _) +
    (∑ p, (H.mixed p).comp (.proj p)).comp (.snd _ _ _)

lemma realizeR_apply (x) :
    H.realizeR n x = (∑ i, x.1 i • H.e i) + ∑ p, H.mixed p (x.2 p) := by
  simp [realizeR]

lemma homog_realizeR (x) :
    (H.R n).gr.Homog 2 (H.realizeR n x) := by
  rw [realizeR_apply]
  exact ((H.R n).gr.piece 2).add_mem
    (Submodule.sum_mem _ fun i _ => (H.homog_e i).smul _)
    (Submodule.sum_mem _ fun p _ => H.homog_mixed p _)

@[simp] lemma observeR_fst (x) (i : Fin n) :
    (H.observeR n x).1 i = H.oneCoord i x := rfl
@[simp] lemma observeR_snd (x) (p : PairIdx n) :
    (H.observeR n x).2 p = H.twoCoord p x := rfl

lemma observe_realize (x) : H.observeR n (H.realizeR n x) = x := by
  refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
  · rw [observeR_fst]
    simp [realizeR_apply,oneCoord_e,oneCoord_mixed]
  · rw [observeR_snd]
    simp [realizeR_apply,twoCoord_e,twoCoord_mixed]

lemma realize_observe_e (i : Fin n) :
    H.realizeR n (H.observeR n (H.e i)) = H.e i := by
  simp [realizeR_apply,oneCoord_e,twoCoord_e]

lemma realize_observe_mixed (p : PairIdx n) (t) :
    H.realizeR n (H.observeR n (H.mixed p t)) = H.mixed p t := by
  simp [realizeR_apply,oneCoord_mixed,twoCoord_mixed, apply_ite]

variable [Nontrivial H]

lemma unary_generates : Generates H.q.form where
  homog := H.q.homog_form
  ind _ _ one form smul add mul x := H.unary_induction x one form smul add mul

lemma R_generates (n) : Generates (fun p : Fin n × H => H.formR p.1 p.2) :=
  H.unary_generates.powers n

omit [Nontrivial H] in
lemma formR_swap (i j : Fin n) (u v) :
    H.formR i u * H.formR j v = -(H.formR j v * H.formR i u) := by
  simpa using (H.R n).comm (H.homog_formR i u) (H.homog_formR j v)

lemma realize_observe {x} (hx : (H.R n).gr.Homog 2 x) :
    H.realizeR n (H.observeR n x) = x := by
  refine (H.R_generates n).eq_pair ((H.realizeR n).comp (H.observeR n)) (.id _ _) ?_ hx
  rintro ⟨i,u⟩ ⟨j,v⟩
  change H.realizeR n (H.observeR n (H.formR i u * H.formR j v)) =
    H.formR i u * H.formR j v
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hm : H.mixed ⟨i,j,hij⟩ (u ⊗πₜ[ℂ] v) = _ := H.mixed_tmul ..
    rw [← hm, realize_observe_mixed]
  · rw [formR_mul,map_smul,map_smul,realize_observe_e]
  · have hm : H.mixed ⟨j,i,hji⟩ (v ⊗πₜ[ℂ] u) = _ := H.mixed_tmul ..
    rw [formR_swap, ← hm,map_neg,map_neg,realize_observe_mixed]

def pairEquiv (n : ℕ) : (H.R n).gr.piece 2 ≃L[ℂ] H.Pairs n :=
  ContinuousLinearEquiv.equivOfInverse'
    ((H.observeR n).comp (Submodule.subtypeL _))
    ((H.realizeR n).codRestrict _ (H.homog_realizeR))
    (ContinuousLinearMap.ext (H.observe_realize))
    (ContinuousLinearMap.ext fun x => Subtype.ext (H.realize_observe x.prop))

@[simp] lemma pairEquiv_apply (x) : H.pairEquiv n x = H.observeR n x := rfl

end OAI.NumberTheory.Langlands.Harmonic
