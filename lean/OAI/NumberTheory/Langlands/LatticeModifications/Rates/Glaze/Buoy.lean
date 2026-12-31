module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealLaws.Clip

/-!
# Gate estimate for transporting a marked digit

One row-mixing brush will give:

* an archimedean transformation L, tiny in blur units,
* an equivariant pair of automorphisms of marking lattice and digit,
* a letter gate g simulating L on messages (clipped error).

Transport compression along L, use precision invariance to absorb the
change of marking, and use message stability and relabeling for g.
The result is the required estimate **and** validity after transforming
the digit state; thus one can iterate the whole argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze

open Compression EN Real

open Lab Canvas

variable {ι B : Type} [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {H : Geo finiteKit}

abbrev adGate (f : D ≃+ D) : Gate D.lab D.lab :=
  ⟨f.toEquiv, True.intro⟩

/-- Compatible digit and archimedean transports. -/
def Aligned (J : Mark ι B D) (L : V ι ≃ₗ[ℝ] V ι) (f : D ≃+ D) : Prop :=
  ∃ l : J.J ≃+ J.J,
    (∀ x, (l x).val = move L (.refl B) x.val) ∧
    ∀ x, J.digit (l x) = f (J.digit x)

variable {J : Mark ι B D} {L : V ι ≃ₗ[ℝ] V ι} {f : D ≃+ D}

lemma Aligned.refines (h : Aligned J L f) (valid : J.Valid)
    (d : ℝ) (x : State H D.lab) :
    Refines J (J.push L (.refl B)) d (push (adGate f) x) x := by
  obtain ⟨l,hl,dig⟩ := h
  let j1 := J.push L (.refl B)
  let a : J.J ≃+ j1.J := J.J.moveEquiv L (.refl B)
  have e1 (j) : (l j).val = (a j).val := hl j
  have e2 (j) : j1.digit (a j) = J.digit j := J.push_digit ..
  have q (j) : J.catalyst.q (a j).val = f (J.digit j) := by
    rw [← e1, J.catalyst_q _ (l j).property]
    exact dig j
  let drop := (Gate.prodUnit D.lab).symm.trans (Gate.unitProd _).symm
  -- Two auxiliary singleton labels, as for Refines.refl.
  refine ⟨?_, ?_, _, _, (adGate f).symm.trans drop, ⟨?_, ?_⟩, ?_⟩
  · rintro v hv
    obtain ⟨j,ej⟩ := a.surjective ⟨v,hv⟩
    rw [← show (l j).val = v from (e1 j).trans (congrArg Subtype.val ej)]
    exact (l j).property
  · rintro v hv
    obtain ⟨vm,v0⟩ := Mark.mem_J0.mp hv
    obtain ⟨j,ej⟩ := l.surjective ⟨v,vm⟩
    rw [← show (a j).val = v from (e1 j).symm.trans (congrArg Subtype.val ej)]
    refine Mark.mem_J0.mpr ⟨(a j).property, ?_⟩
    change j1.digit (a j) = 0
    apply f.injective
    rw [e2, ← dig, ej, v0, map_zero]
  · intro c c'
    obtain ⟨j,hj⟩ := valid.surj (f.symm ((c : D) - c'))
    refine iff_of_true rfl ⟨_,(a j).property,?_⟩
    erw [q,hj, f.apply_symm_apply]
    exact (add_sub_cancel ..).symm
  · intro c j
    obtain ⟨j,rfl⟩ := a.surjective j
    change f.symm ((c : D) + J.catalyst.q (a j).val) = f.symm c + j1.digit (a j)
    rw [q]
    change D at c
    change f.symm (c + f (J.digit j)) = f.symm c + j1.digit (a j)
    rw [map_add, f.symm_apply_apply, e2]
  · rw [push_trans, push_symm_push, ← tile_iff_push, tile_tens, tile_tens,
      tile_unit, tile_unit, mul_one, one_mul]
    rfl

/-- Loss for this arch gate estimate. r controls two errors.
l is log-cardinality of message label. -/
def seep (dim l r : ℝ) :=
  realC * dim * r ^ (1 / 16 : ℝ) +
  realC * dim * r ^ (1 / 3 : ℝ) +
  realC * √(r * (1+l))

variable [Fintype ι]

/-- Clipped error as needed by compression. -/
def mist (m : Msg ι B M) (L : V ι ≃ₗ[ℝ] V ι) (g : Gate M M) :=
  (FinLaw.unif M).expect (fun v =>
    min 1 (‖scaled m.σ (L (m.m v).1 - (m.m (g v)).1)‖))

/-- Certificate for gate g mimicking digit gate f with loss ≤ δ. -/
def Buoy (m : Msg ι B M) (J : Mark ι B D)
    (g : Gate M M) (f : D ≃+ D) (δ : ℝ) : Prop :=
  ∃ L r, Aligned J L f ∧ r ∈ Set.Icc 0 (1/2) ∧ NearId m.σ L r ∧ mist m L g ≤ r ∧
    seep (dimCost ι) (log (Nat.card M)) r ≤ δ

variable [Subsingleton B] [StructuralAPI] [ReadAPI] [RealAPI]
  {m : Msg ι B M} {g : Gate M M}
  {x : State H D.lab} {w d δ : ℝ}

lemma Buoy.turn (h : Buoy m J g f δ) (ordinary : m.smooth = none)
    (ok : OK w m J d x) :
    let y := push (adGate f) x
    OK w m J d y ∧
    dist (push g (compress m J d x)) (compress m J d y) ≤ δ*d*√w := by
  intro y
  obtain ⟨L, r, aligned, ⟨pos,small⟩,near,mist,loss⟩ := h
  let m1 := m.push L (.refl B)
  let j1 := J.push L (.refl B)
  have t := ok.y.transport L (.refl B) pos small near
  rw [observe_extract, observe_extract] at t
  have ok1 : OK w m1 j1 d x :=
    ⟨ok.good, ok.msg.push _ _, ok.mark.push _ _, ok.caps⟩
  obtain ⟨ok2,e,_⟩ := ok1.structural.precision ok.mark (aligned.refines ok.mark d x)
  have ok3 : OK w m J d y := ⟨ok.good,ok.msg,ok.mark,ok2.caps⟩
  refine ⟨ok3, ?_⟩
  obtain ⟨ok4,e',_⟩ := ok3.structural.relabel g.symm
  have clip := ok4.y.clip ok2.y (by exact zero_le_one.trans one_le_realC) ok.nonneg rfl
    (by simp [m1, Msg.pull, Msg.push, ordinary]) (fun _ => Subsingleton.elim ..)
    (ε := r) mist
  rw [observe_extract, observe_extract, e', e, dist_comm] at clip
  rw [← dist_push g.symm, push_symm_push]
  refine (dist_triangle _ _ _).trans ((add_le_add t clip).trans ?_)
  calc
    _ = seep (dimCost ι) (log (Nat.card M)) r * d * √w := by unfold seep; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right loss ok.nonneg) (sqrt_nonneg _)

lemma Buoy.twice {g' : Gate M M} {f' : D ≃+ D}
    (h : Buoy m J g f (δ/2)) (h' : Buoy m J g' f' (δ/2))
    (ordinary : m.smooth = none) (ok : OK w m J d x) :
    let z := push (adGate (f.trans f')) x
    OK w m J d z ∧
    dist (push g' (push g (compress m J d x))) (compress m J d z) ≤ δ*d*√w := by
  have e : push (adGate (f.trans f')) x = push (adGate f') (push (adGate f) x) :=
    push_trans (adGate f) (adGate f') x
  obtain ⟨ok2,l⟩ := h.turn ordinary ok
  obtain ⟨ok3,l'⟩ := h'.turn ordinary ok2
  rw [e]
  refine ⟨ok3, (dist_triangle _ (push g' (compress m J d (push (adGate f) x))) _).trans ?_⟩
  rw [dist_push]
  exact (add_le_add l l').trans_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze
