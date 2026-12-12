module

public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
public import OAI.NumberTheory.Transcendence.Geo.Log.Tower
public import OAI.NumberTheory.Transcendence.Geo.Katz.Jet
import OAI.NumberTheory.Transcendence.Geo.Log.Contract

/-!
# Jets of differential forms

Regularity of `CDGA.JetData` for a tower with one-form generating
base differentials, primitive on pullback.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

variable {A : Type*} [CommRing A] {P : Prelog A} {D E : Diff P}

/-- The jet data given a quotient and distinguished form. -/
def Allows.jet (h : D.Allows E (.id _)) (w : D.Omega) :
    CDGA.JetData D.cdga E.cdga :=
  ⟨h.map, D.gen w⟩

lemma closed_of_span (w : D.Omega) (hw : ∀ x, ∃ a : A, a • w = x) (x) :
    D.cdga.d (D.ι x) = 0 := by
  have mul x y : D.ι x * D.ι y = 0 := by
    obtain ⟨a, rfl⟩ := hw x
    obtain ⟨b, rfl⟩ := hw y
    rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
      D.cdga.mul_self_odd odd_one (D.ι_mem w), smul_zero, smul_zero]
  induction x using omega_induction with
  | dx | dlog => simp
  | add _ _ h k => simp [h, k]
  | smul _ _ h =>
    rw [map_smul, smul_def, CDGA.d_mul, h, mul_zero, d_of, ← ι_dx, mul, add_zero]

@[elab_as_elim]
lemma degree_induction_of_gen {p : (i : ℤ) → (x : D.Forms) → x ∈ D.cdga.deg i → Prop}
    {i : ℤ} {x : D.Forms} (hx : x ∈ D.cdga.deg i)
    (zero : ∀ i, p i 0 (zero_mem _))
    (of : ∀ r, p 0 (D.of r) (D.of_mem _))
    (ι_mul : ∀ m i x h, p i x h → p (i + 1) (D.ι m * x)
      (D.cdga.mul_mem_of_add_eq (add_comm _ _) (D.ι_mem _) h))
    (add : ∀ i x y h k, p i x h → p i y k → p i (x+y) (add_mem h k)) :
    p i x hx := GA.Exterior.deg_induction (p := p) hx zero of ι_mul add

lemma Allows.lifts_id (h : D.Allows E (.id _)) {i y} (hy : y ∈ E.cdga.deg i) :
    ∃ x ∈ D.cdga.deg i, h.map.f x = y := by
  induction hy using degree_induction_of_gen with
  | zero => exact ⟨_, zero_mem _, map_zero _⟩
  | of => exact ⟨_, D.of_mem _, h.map_of _⟩
  | ι_mul m _ _ _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    obtain ⟨m, rfl⟩ := h.surjective_id m
    exact ⟨_, D.cdga.mul_mem_of_add_eq (add_comm _ _) (D.ι_mem m) hx,
      by rw [map_mul, h.map_ι]⟩
  | add _ _ _ _ _ ih ik =>
    obtain ⟨x, hx, rfl⟩ := ih
    obtain ⟨y, hy, rfl⟩ := ik
    exact ⟨_, add_mem hx hy, map_add ..⟩

lemma Allows.jet_regular_of_split (h : D.Allows E (.id _))
    (w : D.Omega) (hc : D.cdga.d (D.ι w) = 0) (hz : h.omegaMap w = 0)
    (v : D.Omega →ₗ[A] A) (hv : v w = 1)
    (s : E.Omega →ₗ[A] D.Omega) (hs : ∀ x, s (h.omegaMap x) = x - v x • w) :
    (h.jet w).Regular := by
  have zw : h.map.f (D.ι w) = 0 := by rw [map_ι, hz, map_zero]
  have co {x} (hx : D.ι w * x = 0) : D.ι w * D.contract v x = x := by
    apply Eq.symm
    rw [← sub_eq_zero]
    simpa only [contract_ι_mul, hv, one_smul, map_zero] using congrArg (D.contract v) hx
  refine ⟨⟨hc, zw, h.lifts_id, ?_⟩, fun _ he => ?_⟩
  · intro i x hx e
    refine ⟨_, D.contract_mem v hx, co ?_⟩
    let S : E.Forms →+* D.Forms := (GA.Exterior.map s).f
    suffices D.ι w * S (h.map.f x) = D.ι w * x by
      change h.map.f x = 0 at e
      rw [← this, e, map_zero, mul_zero]
    clear e
    induction hx using degree_induction_of_gen with
    | zero => simp
    | of a =>
      have t : S (E.of a) = D.of a := GA.Exterior.map_algebraMap s a
      rw [h.map_of, RingHom.id_apply, t]
    | add _ _ _ _ _ ih ik => rw [map_add, map_add, mul_add, mul_add, ih, ik]
    | ι_mul m _ _ _ ih =>
      have t (b) : S (E.ι b) = D.ι (s b) := GA.Exterior.map_ι s b
      have t' : D.ι w * D.ι (s (h.omegaMap m)) = D.ι w * D.ι m := by
        rw [hs, map_sub, _root_.map_smul, mul_sub, mul_smul_comm,
          D.cdga.mul_self_odd odd_one (D.ι_mem w), smul_zero, sub_zero]
      have swap b : D.ι w * D.ι m * b = D.cdga.sign (D.ι m) * (D.ι w * b) := by
        rw [D.cdga.comm_odd odd_one (D.ι_mem w) (D.ι m), mul_assoc]
      rw [map_mul, map_mul, h.map_ι, t, ← mul_assoc, t', swap, ih, ← swap, mul_assoc]
  · change h.map.f _ = _
    rw [← co he, map_mul, zw, zero_mul]

lemma Tower.jet_regular {B : Type*} [CommRing B] {Q : Prelog B}
    {f : A →+* B} {φ : P.Hom Q f} {E F : Diff Q} (t : D.Tower E F φ)
    (w : D.Omega) (hw : ∀ x, ∃ a : A, a • w = x)
    (hp : ∃ v : E.Omega →ₗ[B] B, v (t.abs.omegaMap w) = 1) :
    (t.allows.jet (t.abs.omegaMap w)).Regular := by
  obtain ⟨v, hv⟩ := hp
  let p := LinearMap.id - v.smulRight (t.abs.omegaMap w)
  have pw : p (t.abs.omegaMap w) = 0 := by simp [p, hv]
  have pz (x) : p (t.abs.omegaMap x) = 0 := by
    obtain ⟨a, rfl⟩ := hw x
    rw [map_smulₛₗ, map_smul, pw, smul_zero]
  obtain ⟨s, hs⟩ := t.lift p pz
  refine t.allows.jet_regular_of_split _ ?_ (t.zero _) v hv s hs
  rw [← t.abs.map_ι, ← t.abs.map.map_d, closed_of_span w hw, map_zero]

end OAI.NumberTheory.Transcendence.Diff
