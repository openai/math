module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Picnic
import OAI.NumberTheory.Langlands.LatticeModifications.Wake
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Wall AG Insertion

public lemma raise_discount (j) (δ v) (h : 0 ≤ δ) :
    raise δ v * discount j δ = δ * v * (1-δ-δ^2)^j := by
  have : raise δ v = δ * v * (1+2*δ) := by unfold raise; ring
  have nn : 0 < 1 + 2*δ := by positivity
  rw [this,discount,mul_assoc _ (1+2*δ),mul_div_cancel₀ _ nn.ne']

public lemma discount_nonneg (j : ℕ) {δ : ℝ} (h : 0 ≤ δ) (hp : 0 ≤ 1-δ-δ^2) :
    0 ≤ discount j δ :=
  div_nonneg (pow_nonneg hp _) (by positivity)

variable {R : Roster} {S : Shape R} {O : Layer S}
    {M : Farm O} {X J : Type*}

public lemma quiet_closed {V : Type*} (t : Tip V) :
    IsClosed {e : V → ℝ | (t.map e).Flat} :=
  let c := continuous_apply (A := fun _ => ℝ) (ι := V)
  (isClosed_eq (c t.apex) (c t.shallow)).inter (isClosed_eq (c t.apex) (c t.deep))

variable {p : Potluck M J} {D : Set X} {w : Ward M X}

/-- We may test closed properties at a non-flat touch. -/
public lemma entree (a : w.Attests D)
    {x d} (hx : x ∈ (p.roast D w.fee).region d)
    (P : (VDivR M.param → ℝ) → Prop) (hp : IsClosed {e | P e})
    (holds : ∀ y, p.occurs y d → P (fun v => w.depth * y.eval v)) :
    P (fun v => w.fee v x) := by
  refine Or.resolve_left (a.maintains (fun e => ((p.tip d).map e).Flat ∨ P e)
    ((quiet_closed _).union hp) (fun y => ?_) hx.1) hx.2
  exact or_iff_not_imp_left.mpr fun h =>
    holds y (fun q => h (q.also (w.depth * ·)))

variable [TopologicalSpace X]
    {A B : Type*}
    [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    [Lattice B] [Ranked B] [Lowers B] [OrderBot B]
    {P : Surface X A} {Q : Surface X B}
    {L : Option J → EPicR M.special.gd} {cap trim δ : ℝ} {credit : Option J → ℝ}

public lemma Potluck.Valid.good_roast (h : p.Valid L credit cap trim)
    (r : w.Ready D) (a : w.Attests D) :
    (p.roast D w.fee).Good (w.depth * cap) := by
  have op (d) : IsOpen ((p.roast D w.fee).region d) := r.active_open _
  refine ⟨(r.soft p.peak).restrict (isOpen_iUnion op) (p.roast _ _).halls, ?_, op, ?_⟩
  · intro x hx
    refine a.maintains (fun e => e p.peak ≤ w.depth * cap)
      (isClosed_le (continuous_apply _) continuous_const)
      (fun y => mul_le_mul_of_nonneg_left ?_ r.depth_pos.le) ((p.roast D w.fee).halls hx)
    rw [h.cold]
    exact (h.good _).apex.bound y |>.trans (by simp)
  · intro d d' x hx hx'
    by_contra ne
    refine hx'.2 (entree a hx _ (quiet_closed (p.tip d')) ?_)
    intro y hit
    have flat : ((p.tip d').map y.eval).Flat := by_contra fun k => ne (h.single hit k)
    exact flat.also (w.depth * ·)

public lemma Potluck.Valid.cool (h : p.Valid L credit cap trim)
    (r : w.Ready D) (a : w.Attests D) :
    ∀ d ≠ none, ∀ x ∈ (p.roast D w.fee).region d, w.fee p.peak x ≤ w.depth * trim := by
  rintro (_|j) ne x hx
  · exact (ne rfl).elim
  exact entree a hx (fun e => e p.peak ≤ w.depth * trim)
    (isClosed_le (continuous_apply _) continuous_const)
    (fun y hit => mul_le_mul_of_nonneg_left (h.trim hit) r.depth_pos.le)

private lemma Potluck.spit {k : ℝ} {d : Option J}
    (h : M.VTip (p.tip d) k w.L (cap • VDivR.scalar _))
    (paid : PaidTip w P D cap) (hd : 0 ≤ δ) (hp : 0 ≤ 1-δ-δ^2)
    {v : ℝ}
    (low : w.depth * (δ * k * (1-δ-δ^2)^w.C.dim * v) ≤
      w.C.delta w.depth w.L ((p.tip d).lower δ) ((p.tip d).upper δ)) :
    (p.roast D w.fee).Stake P d δ (w.depth * k) (w.depth * cap)
      (raise δ (w.depth * k) * (discount w.C.dim δ * (w.σ * v))) := by
  have b : ∀ x ∈ D, w.fee (cap • VDivR.scalar _) x ≤ w.depth * cap := by
    intro x hx
    rw [paid.ready.smul _ _ _ hx,paid.ready.scalar _ hx,mul_comm]
  obtain ⟨valid,⟨_,_,lo,hi,bill⟩,nn⟩ := h.stake paid.ready paid.attests paid.rich paid.paid b
    hd hp (p.roast D w.fee) d rfl (fun _ _ => rfl)
  refine ⟨valid,⟨_,_,lo,hi,le_trans ?_ bill⟩,nn⟩
  rw [← mul_assoc,raise_discount _ _ _ hd]
  convert mul_le_mul_of_nonneg_left low paid.ready.nonneg using 1
  ring

variable [Fintype J]
    {C : M.Crop} {fee : Queue M X} {t σ k K target : ℝ}

public lemma Potluck.Valid.serve
    (h : p.Valid L (courses K k) cap trim)
    (low : PaidTip (feastWard C t σ fee (L none)) P D cap)
    (high : ∀ j, PaidTip (feastWard C t σ fee (L (some j))) Q D cap)
    (hw : p.Worth L (courses K k) C target)
    (hd : 0 ≤ δ) (hp : 0 ≤ 1-δ-δ^2) :
    ∃ n, (p.roast D fee).Served P Q none δ (t*k) (t*K) (t*cap) (t*trim) n ∧
      discount C.dim δ * (σ * target) ≤ ∑ d, n d := by
  obtain ⟨v,hv,g⟩ := hw
  have t0 : 0 ≤ t := low.ready.depth_pos.le
  refine ⟨fun d => discount C.dim δ * (σ * v d),⟨h.good_roast low.ready low.attests,
    Potluck.spit (h.good none) low hd hp (g none _ t0 _ hd hp), ?_,
    h.cool low.ready low.attests, ?_⟩, ?_⟩
  · rintro (_|j) ne
    · exact (ne rfl).elim
    exact Potluck.spit (h.good (some j)) (high j) hd hp (g (some j) _ t0 _ hd hp)
  · intro x hx
    exact sub_eq_zero.mpr (congrArg (fun d => fee d x) h.cold)
  · simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv low.ready.nonneg)
      (discount_nonneg _ hd hp)

end OAI.NumberTheory.Langlands.LatticeModifications.Point
