module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.RawPP.Length.LengthAlg

/-!
# Transport of readings
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C} {p : WinRead S} {d : ℝ}

@[expose] public section

/-- Pull a reading along a rank-preserving embedding. -/
def via (p : WinRead S) (f : T.Emb S) : WinRead T :=
  { p with sp := fun x => p.sp (f x) }

theorem via_val (p : WinRead S) (f : T.Emb S)
    {V : C → Type*} {I : Type*} {X : C} (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → T.pred Y) (a : I → ℝ) :
    (p.via f).val t x a = p.val t (fun i => f (x i)) a := rfl

theorem Good.via (h : p.Good d) (f : T.Emb S) : (p.via f).Good d where
  sp_top := by
    intro X
    change p.sp (f ⊤) = ⊤
    rw [f.app_top, h.sp_top]
  inc g _ _ hl := h.inc g (by rw [← f.app_map]; exact f.mono hl)
  rk_sp x := by
    change rk (p.sp (f x)) = _
    rw [h.rk_sp, f.rk_app]
  sp_cyl Y _ x := by
    change p.sp (f (T.ten.cyl Y x)) = p.ten.cyl Y (p.sp (f x))
    rw [f.app_cyl, h.sp_cyl]
  rk_cyl Y _ x := by rw [f.mass_eq]; exact h.rk_cyl ..
  cyl_mark := h.cyl_mark
  anti := h.anti
  rk_mark t X := by rw [f.mass_eq]; exact h.rk_mark ..

theorem Same.via {q : WinRead S} (h : p.Same q) (f : T.Emb S) :
    (p.via f).Same (q.via f) := fun _ _ _ => h ..

end

/-- Change time units by a positive scalar. -/
public theorem Good.respeed (r : ℝ) (hr : 0 < r) (h : p.Good (r*d)) :
    ∃ q : WinRead S, q.Good d ∧
      ∀ {V : C → Type} {I : Type} {X : C} (t : PPTrial V I X)
        (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ),
        q.val t x a = r⁻¹ * p.val t x (fun i => r * a i) := by
  let l := r⁻¹ • p.len
  have hl : l.Strict := fun _ _ _ hx =>
    mul_lt_mul_of_pos_left (p.strict hx) (inv_pos.mpr hr)
  let q : WinRead S :=
    { p with len := l, strict := hl, mark := fun t => p.mark (r*t) }
  have hc (x : ℝ) : max (r*x) 0 = r * max x 0 := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
  refine ⟨q, ?_, fun _ _ _ => rfl⟩
  refine ⟨h.sp_top, h.inc, ?_, h.sp_cyl, ?_, fun t => h.cyl_mark (r*t), ?_, ?_⟩
  · intro X x
    change r⁻¹ * rk (p.sp x) = _
    rw [h.rk_sp, hc, mul_assoc, inv_mul_cancel_left₀ hr.ne']
  · intro Y X
    change ∀ x : p.pred X, r⁻¹ * rk (p.ten.cyl Y x) = r⁻¹ * rk x * S.mass Y
    intro x
    rw [h.rk_cyl, mul_assoc]
  · intro a b hab
    exact h.anti (mul_le_mul_of_nonneg_left hab hr.le)
  · intro t X
    change r⁻¹ * rk (p.mark (r*t) X) = _
    rw [h.rk_mark, hc, hc, ← mul_sub, hc, mul_assoc, inv_mul_cancel_left₀ hr.ne']

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
