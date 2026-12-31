module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Poly
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Zoom.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Transport

/-!
Moving mass obtained from payment on stencils.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open MeasureTheory Crystal

variable {ι F : Type} [Fintype ι] {K : Set (ι → ℝ)}

section

variable {α : Type*}

private def bill (y : ι → ℝ) (H ε : ℝ) (s : F) (p : (ι → ℝ) × ℝ) :
    Addr ι F :=
  ⟨s, y + ε • p.1, H + ε * p.2⟩

private theorem cut_bill (y : ι → ℝ) (H G ε : ℝ) (l : ι → ℝ) (s : F) (p) :
    (bill y H ε s p).cut l (H-G-y ⬝ᵥ l) =
      bill y G ε s (p.1,p.2-p.1 ⬝ᵥ l) := by
  simp only [bill, Addr.cut, add_dotProduct, smul_dotProduct, smul_eq_mul]
  congr 1
  ring

private def list (y : ι → ℝ) (H ε : ℝ) (s : F) (tail : Addr ι F) (L : Faces ι) :=
  L.map (bill y H ε s) ++ [bill y H ε s (0,0), tail]

private theorem cut_list (y : ι → ℝ) (H G ε : ℝ) (l : ι → ℝ) (s : F) (tail) (L : Faces ι) :
    (list y H ε s tail L).map (Addr.cut l (H-G-y ⬝ᵥ l)) =
      list y G ε s (tail.cut l (H-G-y ⬝ᵥ l)) (discountFaces L l) := by
  simp [list, discountFaces, Function.comp_def, cut_bill]

def probe (D : Chart ι F α) (y : ι → ℝ) (H ε : ℝ) (s : F) (u : ι → ℝ) (h : ℝ) :=
  D s (y+ε • u) (H+ε*h)

variable [Lattice α] [OrderBot α]

omit [Fintype ι] in
private theorem heap (D : Chart ι F α) (y : ι → ℝ) (H ε : ℝ) (s : F) (tail) (L : Faces ι) :
    pile D (list y H ε s tail L) = roofCut (probe D y H ε s) L ⊔ tail.bill D := by
  induction L with
  | nil =>
    change _ ⊔ (_ ⊔ ⊥) = _
    rw [sup_bot_eq]
    rfl
  | cons p L ih =>
    change _ ⊔ pile D (list y H ε s tail L) = _
    rw [ih, ← sup_assoc]
    rfl

variable {T : Type} {W : UFrame T} [Ranked α] [Lowers α]
  {Z : Zoom W} {D : Chart ι F α} {z : ι → ℝ} {b : ℝ}
  {y : T → ι → ℝ} {H R : T → ℝ}

lemma price_roof (P : Pays K D) (s t : F) (q : Outline K (D t))
    (p : Aim Z K z b y H R) (G : T → ℝ) {l : ι → ℝ} (hl : 0 ≤ l)
    (valid : ∀ᶠ i in W.f, y i ⬝ᵥ l ≤ H i - G i)
    (A : T → ℝ) (ha : ∀ᶠ i in W.f, A i ≤ H i - G i)
    (L : Faces ι) (h : ℝ) :
    ∀ᶠ i in W.f, let V := probe D (y i) (H i) (Z.ε i) s
                 let U := probe D (y i) (G i) (Z.ε i) s
                 gap (U 0 h) (roofCut U (discountFaces L l)) ≤
                  gap (V 0 h) (roofCut V L ⊔ D t (y i) (A i)) := by
  choose! g gm pay using (fun x hx => P x hx l hl)
  have tight : ∀ᶠ i in W.f, ∀ r ∈ L, y i + Z.ε i • r.1 ∈ g (y i) := by
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.forall_mem_cons]
      exact ((p.tight g gm r.1).mono (fun _ => And.right)).and ih
  filter_upwards [valid,ha,tight,p.tight g gm 0] with i hv hi ht hu
  let ender : Addr ι F := ⟨t,y i,A i⟩
  have e := pay (y i) hu.1 _ (sub_nonneg.mpr hv) (bill (y i) (H i) (Z.ε i) s (0,h))
    (list (y i) (H i) (Z.ε i) s ender L)
    (by
      simp only [list, List.forall_mem_cons, List.mem_append, List.mem_map]
      refine ⟨hu.2, ?_⟩
      rintro _ (⟨r,hr,rfl⟩|m)
      · exact ht r hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl|rfl
        · exact hu.2
        · exact mem_of_mem_nhds (gm _ hu.1))
  unfold discount charge at e
  rw [cut_list, cut_bill, heap, heap] at e
  have cut : (ender.cut l (H i - G i - y i ⬝ᵥ l)).bill D = ⊥ :=
    q.free hu.1 (show A i - _ ≤ 0 by dsimp [ender]; linarith)
  simp only [zero_dotProduct, sub_zero, cut, sup_bot_eq] at e
  exact e

end

universe u
open Filter Set Crystal MeasureTheory
open scoped ENNReal

variable {T : Type} {W : UFrame T}
  {I : Type u} {U : UFrame I} {a : Sound U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}] {X : ∀ i, C i} (Z : Zoom W)

variable {D : Chart ι F (a.Pic X)} {z : ι → ℝ} {b c : ℝ}
  {y : T → ι → ℝ} {H G R : T → ℝ} {s : F} {l : ι → ℝ}

namespace Zoom
omit [Fintype ι] in
lemma see_roof (D : Chart ι F (a.Pic X)) (y : T → ι → ℝ) (H : T → ℝ) (s : F)
    (L : Faces ι) :
    Z.see a X (fun i => roofCut (probe D (y i) (H i) (Z.ε i) s) L) =
      roofCut (Z.test (D s) y H) L := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    simp only [roofCut]
    rw [see_sup, ih]
    rfl

variable {Z}
  (w : Z.Witness (D s) y H) (u : Z.Witness (D s) y G)
  (P : Pays K D) (p : Aim Z K z b y H R)
include P p

/-- Tangential price inequality, with erased denominator allowed. -/
lemma move_roof (t : F) (q : Outline K (D t)) (hl : 0 ≤ l)
    (valid : ∀ᶠ i in W.f, y i ⬝ᵥ l ≤ H i - G i)
    (A : T → ℝ) (ha : ∀ᶠ i in W.f, A i ≤ H i - G i)
    (L : Faces ι) (h : ℝ) :
    (elen _).eGap (u.spec.plane 0 h) (roofCut u.spec.plane (discountFaces L l)) ≤
      (elen _).eGap (w.spec.plane 0 h)
        (roofCut w.spec.plane L ⊔ Z.see a X (fun i => D t (y i) (A i))) := by
  rw [u.eqn, w.eqn, ← see_roof, ← see_roof, ← see_sup]
  unfold test
  apply le_of_tendsto_of_tendsto (Z.see_eGap _ _) (Z.see_eGap _ _)
  filter_upwards [price_roof P s t q p G hl valid A ha L h] with i hi
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hi (Z.pos i).le)

lemma move_skim (q : Outline K (D s)) (hl : 0 ≤ l)
    (valid : ∀ᶠ i in W.f, y i ⬝ᵥ l ≤ H i - G i)
    (L : Faces ι) (h : ℝ) :
    (∫ x, skim L h (x+l) ∂u.spec.μ) ≤ ∫ x, skim L h x ∂w.spec.μ := by
  have e := (move_roof w u P p s q hl valid _ (Eventually.of_forall fun _ => le_rfl) L h).trans
    ((elen _).eGap_anti_right _ le_sup_left)
  rw [Spectrum.gap_roof, Spectrum.gap_roof] at e
  simp only [skim_discount] at e
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => le_max_right ..))).mp e


lemma moves (q : Outline K (D s)) (p' : Aim Z K z c y G R) :
    Moves z (b-c) u.spec.μ w.spec.μ := by
  intro l hl S hS
  have valid : ∀ᶠ i in W.f, y i ⬝ᵥ l ≤ H i - G i := by
    have t := (show Continuous (· ⬝ᵥ l) by unfold dotProduct; fun_prop).tendsto z
    filter_upwards [(t.comp p.point).eventually_lt (p.fee.sub p'.fee) hl.2] with i hi
    have e : R i * (y i ⬝ᵥ l) < R i * (H i - G i) := by
      rw [mul_sub, ← smul_eq_mul, ← smul_dotProduct]
      exact hi
    exact (lt_of_mul_lt_mul_left e (p.scale i).le).le
  refine translate_of_tent _ _ _ ?_ hS
  intro r _ a
  obtain ⟨L,hL⟩ := roof_norm (l+a)
  have e (x) : skim L r x = tent r (x-l-a) := by
    rw [skim, hL, tent, sub_sub, max_comm]
  have f := move_skim w u P p q hl.1 valid L r
  simpa only [e, add_sub_cancel_right] using f

variable [W.CI] [StereoAPI.{0,u}]

lemma uniform_witness (k : GoodCone K) (q : Outline K (D s))
    (hc : 0 ≤ c) (g : Clear K (D s) c) :
    w.spec.μ = ENNReal.ofReal c • volume.restrict (simplex z b) := by
  obtain ⟨m,d⟩ := w.clear k p q g
  apply uniform_of_moves p.depth p.height hc m d
  intro B hB
  have a' := p.reaim (p.height.trans hB)
  obtain ⟨u⟩ := witness_clear k a' q g
  exact ⟨u.spec.μ, u.spec.finite, (u.clear k a' q g).1, moves u w P a' q p⟩

variable [Preorder F] [Zero F] {δ : F → ℝ}

/-- Construct a full slit on the spot. -/
lemma slit_of_aim (k : GoodCone K) (q : Tidy K δ D)
    (hc : 0 ≤ c) (g : Clear K (D 0) c) (d : ∀ s, 0 ≤ δ s) :
    Nonempty (Z.Slit D δ c z b y H) := by
  let w (s : F) := (witness_clear k p (q.outline s) (q.clear g s)).some
  refine ⟨⟨fun s => (w s).spec, ?_, ?_, ?_⟩⟩
  · intro s u t
    exact congrFun (congrFun (w s).eqn.symm u) t
  · intro s
    exact uniform_witness (w s) P p k (q.outline s) (mul_nonneg (d s) hc) (q.clear g s)
  · intro s t le r hr
    refine Spectrum.mask_mono_plane _ _ ?_ hr
    intro u h
    rw [(w t).eqn, (w s).eqn]
    unfold test
    apply see_mono
    exact (p.mem k u).mono fun _ hx => q.anti hx le _

end Zoom

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
