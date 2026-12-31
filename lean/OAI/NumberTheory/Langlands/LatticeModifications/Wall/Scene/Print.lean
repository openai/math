module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Ripple
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Bounded
import OAI.NumberTheory.Langlands.LatticeModifications.PathDegree
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Spirit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Site
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail
import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH

/-!
# Producing ripples from a tier exhaustion

Voltage-corrected price potentials need only be available on growing exhaustion
levels. Deep wire potentials moreover only have a physical lower bound on a
specific archipelago (refined terminal degree vector).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Berk Sampling Set Filter Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable (C : Scene S F)

def morale (x : C.Strings) (i : R.I) := (x i).spirit

variable {C} {C' : Scene S F} {x : C.Strings} {y : C'.Strings}

lemma CrossNear.morale {s} (h : CrossNear (.const s) x y) (hs : 0 < s) :
    C.morale x = C'.morale y := by
  funext i
  have a : Tags.String.Synch s (x i) (y i) := ⟨h.lat i,h.aux i⟩
  exact a.spirit rfl hs

lemma CrossNear.bounded_same {s} (h : CrossNear (.const s) x y) (hs : 0 < s) {n} :
    C.Bounded x n ↔ C'.Bounded y n :=
  forall_congr' fun i => (h.lat i (Fin.last _)).bounded_iff hs

/-- Connectivity input for the terminal-degree tracer. -/
def CurvePath (F : FieldOver R.toGround) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A],
    IsCurve A → PreconnectedSpace (Berk A)

lemma tracer_morale [MatchAPI] (hc : CurvePath (R := R) F)
    (b : ℝ) (m) : C.Tracer b {x | C.morale x = m} where
  ball {x} hx _ hs y hy :=
    (CrossNear.morale (crossNear_iff.mpr hy) hs).symm.trans hx
  path {A} _ _ _ _ _ _ _ {p} ha hp := by
    let := hc ha
    rintro ⟨z,hz⟩ z'
    apply Eq.trans _ hz
    funext i
    exact Path.spirit hp i z' z

variable (C)

def Print (w : S.Panel → ℝ) (b : ℝ) (u : C.Strings → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] (_ : IsCurve A)
    (p : C.Path A) {r}, r ≤ b → p.Harbor r n →
    (∀ z, C.Bounded (p.strings z) n) →
    AW (inner F.K A) (ε*r) (fun z => u (p.strings z) - p.current w z)

variable {C} {w : S.Panel → ℝ} {b : ℝ} {u : C.Strings → ℝ}
variable {n : ℕ} {ε : ℝ}

lemma Print.weaken (h : C.Print w b u n ε) {m η} (hm : m ≤ n) (he : ε ≤ η) :
    C.Print w b u m η := by
  intro _ _ _ _ _ _ _ ha p r hr hp hb
  obtain ⟨v,hv,hd⟩ := h ha p hr (hp.mono le_rfl hm) fun z => (hb z).weaken (by exact_mod_cast hm)
  exact ⟨v,hv,fun z => (hd z).trans (mul_le_mul_of_nonneg_right he hp.nonneg)⟩

lemma Print.shift (h : C.Print w b u n ε) (k : ℝ) :
    C.Print w b (fun x => u x + k) n ε := by
  intro _ _ _ _ _ _ _ ha p r hr hp hb
  obtain ⟨v,hv,hd⟩ := h ha p hr hp hb
  refine ⟨fun z => v z + k, ?_, fun z => ?_⟩
  · intro x hx
    obtain ⟨c,hx,hp⟩ := hv x hx
    refine ⟨c,hx,?_⟩
    simp only [Function.comp_def, Pi.neg_apply, neg_add']
    exact hp.add (BLine.wpshAt_const _)
  · dsimp
    rw [show u (p.strings z) + k - p.current w z - (v z + k) =
      u (p.strings z) - p.current w z - v z by ring]
    exact hd z

lemma Print.flat (h : C.Print w b u n ε) (hb : 0 ≤ b)
    {B} (hB : ∀ x ∈ B, C.Bounded x n) :
    C.FlatWS u B := by
  intro _ _ _ _ _ _ _ ha x hz
  obtain ⟨v,hv,hd⟩ := h ha x.path hb (x.harbor.mono le_rfl (Nat.zero_le n))
    (fun z => hB _ (hz z))
  have he (z) : u (x.strings z) = v z := by
    simpa [Path.current, Path.voltage_zero _ x.harbor, sub_eq_zero] using hd z
  simp_rw [he]
  exact hv

variable {I : Type*} {U : UFrame I} {c : I → Scene S F}

lemma ripple_of_print [MatchAPI] {u : ∀ i, (c i).Strings → ℝ}
    {trace : Set C.Strings} {M : ℝ}
    (hb : 0 ≤ b) (hc : C.Converges U c) (ht : C.Tracer b trace)
    (hp : ∀ n ε, 0 < ε → ∀ᶠ i in U.f, (c i).Print w b (u i) n ε)
    (hl : ∀ n : ℕ, ∀ᶠ i in U.f, ∀ x ∈ trace, ∀ y, (c i).Bounded y n →
      (c i).morale y = C.morale x → M ≤ u i y) :
    C.Ripple U c b M w u trace where
  converges := hc
  tracer := ht
  flat {x} hx s hs := by
    obtain ⟨m,hm⟩ := C.exists_bounded x
    filter_upwards [hp m.toNat 1 one_pos, hl m.toNat] with i pi low
    have hy y (h : CrossNear (.const s) x y) : (c i).Bounded y m.toNat :=
      ((h.bounded_same hs).mp hm).weaken (Int.self_le_toNat _)
    exact ⟨fun y h => low _ hx y (hy y h) (CrossNear.morale h hs).symm, pi.flat hb hy⟩
  path {A} _ _ _ _ _ _ {n} {x} ha hx ht η he := by
    obtain ⟨m,hm⟩ := Path.bounded hx
    let k := max n m.toNat
    filter_upwards [hp k (η/(b+1)) (by positivity), hl k] with i pi low y hy h
    have bd z : (c i).Bounded (y.strings z) k :=
      (((h z).bounded_same one_pos).mp (hm z)).weaken (by unfold k; omega)
    refine ⟨fun z => low _ (ht z) _ (bd z) ((h z).morale one_pos).symm, ?_⟩
    obtain ⟨v,hv,hd⟩ := pi ha y le_rfl (hy.mono le_rfl (le_max_left ..)) bd
    refine ⟨v,hv,fun z => (hd z).trans ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < b+1)]
    linarith
