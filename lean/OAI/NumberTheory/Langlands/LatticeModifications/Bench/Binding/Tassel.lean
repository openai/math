module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding.RankVia
public import OAI.NumberTheory.Langlands.StockVault
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Tinsel
public import OAI.NumberTheory.Langlands.Stock.Step

/-! # Rank actor -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding
open scoped Ac
open Thread

variable {I : Type} {U : UFrame I} {B : I → Bench}
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    {W : ∀ i, Stock A (B i).S} {d : ∀ i, (W i).F.Scales 1}
    [Serre.Available.{0}] (l : Binding B W)
    (R : Stock.Step U W d)

local notation "P" => U.ranked (fun _ => A)
local notation "Q" => U.ranked (fun i => Stock.C (W i))
local notation "v" => l.via U d
local notation "G" => Stock.Step.functor U W d

@[instance_reducible]
def render : Renderer U B R.stock.F where
  via := v
  showArr f := (Q).map _ _ fun i => (l.year i).arr (f i)

lemma clasp (x y) : (l.render R).clasp x y =
    (Q).map (G ((v) x ⊗ₒ (v) y)) (G ((v) (x ⊗ₒ y))) fun i => (l.year i).clasp _ _ :=
  R.map ((v) x ⊗ₒ (v) y) ((v) (x ⊗ₒ y)) (fun i => ((l.year i).t.mul _ _).hom)

lemma genuine : (l.render R).Genuine R.stock.A where
  same h := (Q).map_congr_ae _ _ (h.mono fun i e => congrArg _ e)
  seq _ _ := ((Q).map_congr _ _ (fun i => (l.year i).arr_seq _ _)).trans ((Q).map_seq ..)
  passive f := Eq.trans ((Q).map_congr _ _ fun i => (l.fits i).passive _) (R.map _ _ _).symm
  right_sq {x y} f z := by
    rw [clasp,clasp]
    change R.port.active.wr ((Q).map (G ((v) x)) (G ((v) y)) _) ((v) z) ≫ₐ _ =
      _ ≫ₐ (Q).map (G ((v) (x ⊗ₒ z))) (G ((v) (y ⊗ₒ z))) _
    erw [R.wr_map,← (Q).map_seq,← (Q).map_seq]
    exact (Q).map_congr _ _ fun i => (l.fits i).wr ..

lemma clear : (l.render R).Clear R.stock.stored.vault (len _) where
  toGenuine := l.genuine R
  deep := R.stock.deep R.scales
  rank_nn := (len _).nonneg
  weight := l.length U d
  holds h := R.supports_map _ _ _ _ (h.mono fun i k => (l.fits i).holds k)
  lift {x y r} b {g} k := by
    obtain ⟨f,h,e⟩ := R.lift _ b _ _ _ k
    have this (i) : ∃ t : (B i).Arr (x.1 i) (y.1 i), (l.year i).arr t = f i ∧
        ((B i).S.Bank (r i) → (B i).s.Supports (r i) t) := by
      by_cases a : (B i).S.Bank (r i)
      · obtain ⟨_,s,p⟩ := (l.fits i).lift a (h i)
        exact ⟨_,p, fun _ => s⟩
      · exact ((l.fits i).full (f i)).imp fun _ j => ⟨j,fun w => (a w).elim⟩
    choose t a s using this
    exact ⟨t,((U.store_bank _ _).mp b).mono s,((Q).map_congr _ _ a).trans e⟩

variable (z : R.stock.A.Zoom (len _))

@[instance_reducible]
def tassel : (l.setting U).Tinsel (P).cat where
  rank := len _
  F := R.stock.F
  action := z.act
  zip := z.zip
  active := R.stock.A
  vault := R.stock.stored.vault
  render := l.render R
  tie _ := (Q).iso _ _ fun i => (l.year i).iso _

lemma good : (l.tassel R z).Good where
  clear := l.clear R
  tie {x y} f := by
    change (Q).map ((l.setting U).see x) ((l.setting U).see y) _ ≫ₐ
      (Q).map _ (G ((v) y)) _ =
        (Q).map _ (G ((v) x)) _ ≫ₐ (Q).map _ _ _
    erw [← (Q).map_seq,← (Q).map_seq]
    exact (Q).map_congr _ _ fun i => (l.year i).read (f i)
  active := z.as_active
  scales := z.scales

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding
