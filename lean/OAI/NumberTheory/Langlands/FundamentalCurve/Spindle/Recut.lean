module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# Transporting cell prices through equivariant box presentations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {X Y Z W : C} {s : Sheet S X} {t : Sheet S Z}

structure Recut (s : Sheet S X) (t : Sheet S Z)
    (a : IsoA X Z) (σ : t.slot ≃ s.slot) : Prop where
  reg (K : Sb X) : t.reg (a.sub K) ↔ s.reg K
  g {K} : s.reg K → t.g (a.sub K) = (s.g K).submatrix σ σ

variable {a : IsoA X Z} {b : IsoA Y W} {R : RelA X Y} {T : RelA Z W}
variable {σ : t.slot ≃ s.slot}

def OnRel (a : IsoA X Z) (b : IsoA Y W) (R : RelA X Y) (T : RelA Z W) : Prop :=
  ∀ x y, T (a.hom x) (b.hom y) ↔ R x y

namespace OnRel

omit [Tensor C]
lemma pull (h : OnRel a b R T) (K : Sb Y) :
    T.pull (b.sub K) = a.sub (R.pull K) := by
  apply le_antisymm
  · rintro z ⟨_, ⟨y,hy,rfl⟩, hz⟩
    obtain ⟨x,rfl⟩ := a.hom_epic z
    exact ⟨_, ⟨y, hy,(h x y).mp hz⟩, rfl⟩
  · rintro _ ⟨x, ⟨y,hy,hx⟩,rfl⟩
    exact ⟨_, ⟨y,hy,rfl⟩,(h x y).mpr hx⟩

lemma ker (h : OnRel a b R T) : T.ker = a.sub R.ker := by simpa using h.pull ⊥
lemma dom (h : OnRel a b R T) : T.dom = a.sub R.dom := by simpa using h.pull ⊤

lemma range (h : OnRel a b R T) : T.range = b.sub R.range :=
  (show OnRel b a R.flip T.flip from fun y x => h x y).dom

end OnRel

structure Rebill (s : Sheet S X) (t : Sheet S Z)
    (R : RelA X Y) (T : RelA Z W)
    (b : IsoA Y W) (σ : t.slot ≃ s.slot) : Prop where
  range : T.range = b.sub R.range
  reg (K : Sb Y) : t.reg (T.pull (b.sub K)) ↔ s.reg (R.pull K)
  g {K} : s.reg (R.pull K) →
    feeCell t T (b.sub K) = (feeCell s R K).submatrix σ σ

lemma Rebill.sum (h : Rebill s t R T b σ) (r : Cell s R) :
    sumCell t T = (sumCell s R).submatrix σ σ := by
  simpa only [sumCell,feeCell,map_top,RelA.pull_top] using h.g (K := ⊤) (by
    rw [RelA.pull_top]; exact r.hi)

lemma Recut.rebill (h : Recut s t a σ) (r : Cell s R)
    (k : OnRel a b R T) :
    Rebill s t R T b σ where
  range := k.range
  reg K := by rw [k.pull,h.reg]
  g hk := by
    rw [feeCell,k.pull,k.ker,h.g hk,h.g r.lo]
    rfl

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

lemma Rebill.expand {R' T'} (h : Rebill s t R T b σ)
    (hs : Board s) (ht : Board t)
    (c : ContainsCell s R' R) (d : ContainsCell t T' T) :
    Rebill s t R' T' b σ where
  range := by rw [← d.range,← c.range,h.range]
  reg K := by rw [← d.reg ht,← c.reg hs,h.reg]
  g hk := by
    have k := (c.reg hs _).mpr hk
    rw [← d.fee ht ((h.reg _).mpr k), h.g k, c.fee hs k]

namespace Recut

variable {w : Ctx Noise} {E F : N} {K : Sb (S.room w E)}

/-- Images improve degree under passive maps: exchange against zero. -/
lemma push_le (f : Mor E F) (hk : S.Regular w E K)
    {P : M.Sq w.pos} (hp : M.PSD P) :
    S.d P K ≤ S.d P ((S.move _ f).push K) := by
  have hb := (Booth.laws (S := S)).regular_bot w F
  have h := Booth.laws.exchange f hk hb hp
  rw [sup_bot_eq,show S.d P (⊥ : Sb (S.room w F)) = 0 by
    simp [Stage.d,Booth.laws.g_bot], add_zero] at h
  exact h.trans (add_le_of_nonpos_left (Booth.laws.semistable
    (Booth.laws.regular_inf hk (Booth.laws.regular_pull _ hb)) hp))

omit [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S] in
lemma splitPull (f : Mor E F) (g : Mor F E) (b : f ≫ₐ g = aid _) :
    (S.move w g).push ((S.move w f).push K) = K := by
  rw [← Mor.seq_push,Stage.move,Stage.move,tMap_seq_tMap, Mor.aid_seq,
    ← AF.map_seq,b,AF.map_aid]
  simp

lemma splitReg (f : Mor E F) (g : Mor F E) (b : f ≫ₐ g = aid _) :
    S.Regular _ _ ((S.move _ f).push K) ↔ S.Regular _ _ K :=
  ⟨fun h => by simpa only [splitPull f g b] using Booth.laws.regular_push g h,
    Booth.laws.regular_push _⟩

lemma splitFee (f : Mor E F) (g : Mor F E) (b : f ≫ₐ g = aid _)
    (hk : S.Regular w E K) :
    S.g _ _ ((S.move _ f).push K) = S.g _ _ K := by
  have hl := Booth.laws.regular_push f hk
  apply M.ext_square (Booth.laws.herm hl) (Booth.laws.herm hk)
  intro x
  have k := push_le g hl (M.psd_square x)
  rw [splitPull f g b] at k
  exact le_antisymm k (push_le f hk (M.psd_square x))

end Recut
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
