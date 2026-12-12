module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Coordinates
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Character

/-! The K-symbol and universal trace class. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory YTools Cell Raw Plus

namespace Trace

variable (M : RingKModel)
variable {R S : CommRingCat.{0}} {n : ℕ}

def value (x : Fin n → Rˣ) : (M.K.obj R).E (-n) :=
  (M.eta R).f _ (Words.symbol x)

lemma cycle (x : Fin n → Rˣ) : (M.K.obj R).Cycle (value M x) :=
  (Words.cycle_symbol _).map (M.eta R)

lemma ch_gen (x : Fin n → Rˣ) :
    ((Cube.ch M n).app _).f _ (qfree.gen (Cube n) _ x) = value M x := by
  rw [Cube.ch, NatTrans.comp_app,Cx.comp_f,AddMonoidHom.comp_apply, Cube.σ_gen]; rfl

lemma map_value (f : R ⟶ S) (x : Fin n → Rˣ) :
    (M.K.map f).f _ (value M x) = value M (Units.map f.hom.toMonoidHom ∘ x) := by
  rw [← ch_gen,← AddMonoidHom.comp_apply, ← Cx.comp_f,← NatTrans.naturality,
    Cx.comp_f,AddMonoidHom.comp_apply,qfree.gen_nat,ch_gen]; rfl

lemma shift_mk {X Y : Cx} (f : X ⟶ Y) {i s j} (e : i+s=j) (x) :
    (f.shift s).f i (Cx.shift.mk e x) = Cx.shift.mk e (f.f j x) := by subst j; rfl

lemma value_succ (x : Fin (n+1) → Rˣ) :
    value M x = (M.loop (x 0)).f _
      (Cx.shift.mk (by omega) (value M (x ∘ Fin.succ))) := by
  rw [value,Words.symbol_loop, ← AddMonoidHom.comp_apply, ← Cx.comp_f, ← M.eta_loop,
    Cx.comp_f,AddMonoidHom.comp_apply, shift_mk]
  rfl

lemma value_z (x : Fin 0 → Rˣ) :
    (M.K.obj R).cl (value M x) = M.one R := by
  rw [value, ← Cx.Hom.H_cl _ (Words.cycle_symbol _), Words.symbol]
  rfl

lemma value_one (x : Fin 1 → Rˣ) :
    (M.K.obj R).cl (value M x) = M.kum (x 0) := by
  rw [value, ← Cx.Hom.H_cl _ (Words.cycle_symbol _), Words.symbol_one]
  rfl

open Box

variable (k : Type) [Field k]

def strict (n) : (J k n).yoneda ⟶ Theory k M :=
  Global.send (rep k n) n ≫ globalizeMap k (Cube.ch M n)

lemma here_strict (n) :
    here (strict M k n) () (-n) = value M (tuple k n) := by
  rw [strict,here_comp,Global.here_send]
  exact ch_gen M (tuple k n)

def θ (n) : Raw (J k n) (Theory k M) := yonedaCl (strict M k n)

lemma run (n) :
    Slice.run (add_neg_cancel _) (θ M k n) =
      (M.obj (Reg (box k n))).cl (value M (tuple k n)) := by
  rw [θ, Slice.run_cl, here_strict]; rfl

lemma reset_θ (i : Fin n) : pre (Box.reset k i) (θ M k n) = 0 := by
  rw [θ,pre_cl,strict,← Category.assoc,
    Box.reset, Global.natural _ _ _ _ _ (compatible_reset k i), Category.assoc]
  have w : globalizeMap k (qfree.map (Cube.reset i) _) ≫ globalizeMap k (Cube.ch M n) = 0 :=
    show globalizeMap k (qfree.map (Cube.reset i) _ ≫ Cube.ch M n) = 0 by
      rw [Cube.ch, ← Category.assoc, Cube.σ_reset, Limits.zero_comp]
      rfl
  rw [w, Limits.comp_zero,map_zero]

lemma bass_value (n) :
    ((bass k M).app (Opposite.op (box k n))).f (-(n+1:ℕ) : ℤ)
      (Cx.shift.mk (by omega) (value M (tuple k n))) =
        value M (tuple k (n+1)) := by
  rw [value_succ M (tuple k (n+1)), tuple_zero]
  change (M.loop _).f _ (((M.K.map (sections (SmFT.snd _ _))).shift 1).f _ _) = _
  rw [shift_mk,map_value,
    show tuple k (n+1) ∘ Fin.succ = unitMap (SmFT.snd _ _) ∘ tuple k n
      from funext (tuple_succ k)]
  rfl

lemma succ (n) :
    pre (succIso k n).hom (θ M k (n+1)) = suspend M (θ M k n) := by
  apply (view _ _).injective
  rw [view_suspend,succIso,Iso.trans_hom,pre_comp,view_of,θ,pre_cl,restrict_cl,
    θ,shift_cl,post_cl]
  refine congrArg yonedaCl (yoneda_hom_ext ?_)
  rintro ⟨⟩ i hi
  have ei : i = (-(n+1:ℕ) : ℤ) := by
    simp [J,Slice] at hi
    omega
  subst i
  rw [← here, ← here, ← res, ← shifted, here_comp, here_res,
    here_shifted _ _ (show _ = -(n:ℤ) by omega) (by simp [J,Slice]),
    here_spot (inc_spot k n), op_id]
  erw [(Theory k M).map_id, here_strict,here_strict]
  exact (bass_value M k n).symm

end Trace
end OAI.NumberTheory.Transcendence.MixedTate.DAK
